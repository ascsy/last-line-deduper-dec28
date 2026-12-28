// Last-Line Deduper for make.fun's fastest Node 22 dedup bounty.
// Reads the single /input/<id>.in file as raw bytes and writes the
// deduplicated text to /output/<id>.out: one copy of every distinct
// line, the copy at its last occurrence, kept lines in the order of
// those last occurrences. Lines end at LF (0x0A) and nowhere else and
// are compared byte-exactly, so everything works on bytes, never on
// decoded text (no BOM, accent or separator surprises).
//
// Walking the file backwards byte by byte, the first time a line is
// met is its last occurrence, so a line is kept exactly when it is not
// already in the table of lines met so far. Kept lines are copied
// together into the tail of the same buffer, backwards, so the answer
// ends up as one suffix slice with no second pass and no output
// allocation. A kept line's table entry points at its copied bytes in
// that suffix, which later (earlier) copies never overwrite, so byte
// comparisons always read intact bytes.
//
// Lines of one or two bytes are remembered in a direct flag table.
// Other short lines (up to 6 bytes) pack exactly into one JS number
// (a leading 1 followed by the bytes in base 256, under 2^49), so
// their table needs no byte comparison at all. Longer lines go in a
// second table keyed by a 32-bit FNV-1a hash of every byte plus the
// length, and a hash match is always confirmed by comparing all the
// bytes, so planted hash collisions cannot merge different lines.
const fs = require("fs");

const inputDir = process.env.MAKEFUN_INPUT_DIR || "/input";
const outputDir = process.env.MAKEFUN_OUTPUT_DIR || "/output";
const name = fs.readdirSync(inputDir).find((entry) => entry.endsWith(".in"));
const data = fs.readFileSync(inputDir + "/" + name);
const n = data.length;

// Table sizes: a power of two near an eighth of the byte count keeps
// the load factor low for the short lines that dominate these files,
// and both tables grow (rehashing) if a file ever holds more distinct
// lines than that, so no input size is a failure mode.
let shortCap = 1024;
while (shortCap < n / 8 && shortCap < 2097152) shortCap *= 2;
let shortMask = shortCap - 1;
let shortKeys = new Float64Array(shortCap); // 0 = empty, else packed line
let shortCount = 0;

let longCap = 32768;
let longMask = longCap - 1;
let longHash = new Uint32Array(longCap);
let longStart = new Int32Array(longCap).fill(-1); // -1 = empty, else kept copy
let longLen = new Int32Array(longCap);
let longCount = 0;

// One flag per possible one- or two-byte line: 256 + 65536 of them,
// plus one for an empty line, which the brief promises never occurs.
const tinySeen = new Uint8Array(65793);

function mix(h) {
  h ^= h >>> 16;
  h = Math.imul(h, 0x85ebca6b);
  h ^= h >>> 13;
  h = Math.imul(h, 0xc2b2ae35);
  h ^= h >>> 16;
  return h;
}

function growShort() {
  const old = shortKeys;
  shortCap *= 2;
  shortMask = shortCap - 1;
  shortKeys = new Float64Array(shortCap);
  for (let i = 0; i < old.length; i++) {
    const key = old[i];
    if (key === 0) continue;
    // Recompute the hash the packing loop made: FNV-1a over the bytes,
    // which are the base-256 digits of the key below its leading 1.
    let h = 0x811c9dc5 | 0;
    let rest = key;
    const bytes = [];
    while (rest > 1) {
      const b = rest % 256;
      bytes.push(b);
      rest = (rest - b) / 256;
    }
    for (let j = bytes.length - 1; j >= 0; j--) {
      h = Math.imul(h ^ bytes[j], 0x01000193);
    }
    let slot = (h ^ (h >>> 16)) & shortMask;
    while (shortKeys[slot] !== 0) slot = (slot + 1) & shortMask;
    shortKeys[slot] = key;
  }
}

function growLong() {
  const oldHash = longHash;
  const oldStart = longStart;
  const oldLen = longLen;
  longCap *= 2;
  longMask = longCap - 1;
  longHash = new Uint32Array(longCap);
  longStart = new Int32Array(longCap).fill(-1);
  longLen = new Int32Array(longCap);
  for (let i = 0; i < oldStart.length; i++) {
    if (oldStart[i] < 0) continue;
    let slot = mix(oldHash[i] | 0) & longMask;
    while (longStart[slot] >= 0) slot = (slot + 1) & longMask;
    longHash[slot] = oldHash[i];
    longStart[slot] = oldStart[i];
    longLen[slot] = oldLen[i];
  }
}

let outPos = n; // kept lines accumulate in data[outPos..n)
let end = n - 1; // index of the LF ending the current line
for (let scan = n - 2; scan >= -1; scan--) {
  if (scan >= 0 && data[scan] !== 0x0a) continue;
  const start = scan + 1;
  const len = end - start;
  let keep = false;
  if (len <= 2) {
    const flag =
      len === 2
        ? 256 + data[start] * 256 + data[start + 1]
        : len === 1
          ? data[start]
          : 65792;
    if (tinySeen[flag] === 0) {
      tinySeen[flag] = 1;
      keep = true;
    }
  } else if (len <= 6) {
    // Pack the line exactly (leading 1, then bytes in base 256) and
    // hash it in the same pass over its bytes.
    let key = 1;
    let h = 0x811c9dc5 | 0;
    for (let i = start; i < end; i++) {
      const b = data[i];
      key = key * 256 + b;
      h = Math.imul(h ^ b, 0x01000193);
    }
    let slot = (h ^ (h >>> 16)) & shortMask;
    for (;;) {
      const seen = shortKeys[slot];
      if (seen === key) break;
      if (seen === 0) {
        shortKeys[slot] = key;
        keep = true;
        if (++shortCount * 4 > shortCap * 3) growShort();
        break;
      }
      slot = (slot + 1) & shortMask;
    }
  } else {
    let h = (0x811c9dc5 ^ len) | 0;
    for (let i = start; i < end; i++) {
      h = Math.imul(h ^ data[i], 0x01000193);
    }
    const hash = h >>> 0;
    let slot = mix(h) & longMask;
    for (;;) {
      const keptStart = longStart[slot];
      if (keptStart < 0) {
        // Reserve the slot now; fill in where the copy lands below.
        longHash[slot] = hash;
        longLen[slot] = len;
        longStart[slot] = outPos - len - 1;
        keep = true;
        if (++longCount * 4 > longCap * 3) growLong();
        break;
      }
      if (
        longHash[slot] === hash &&
        longLen[slot] === len &&
        data.compare(data, keptStart, keptStart + len, start, end) === 0
      ) {
        break; // an identical line was already kept from further down
      }
      slot = (slot + 1) & longMask;
    }
  }
  if (keep) {
    outPos -= len + 1;
    // Destination is at or after start, so this never touches the
    // unscanned prefix, and it is the line's own place (nothing to
    // copy) while no duplicate has been dropped below it yet. Short
    // lines copy byte by byte backwards, which beats a Buffer.copy
    // call at these lengths and cannot clobber unread source bytes;
    // longer ones use memmove.
    if (outPos !== start) {
      if (len <= 24) {
        for (let i = len; i >= 0; i--) data[outPos + i] = data[start + i];
      } else {
        data.copy(data, outPos, start, end + 1);
      }
    }
  }
  end = scan;
}

fs.mkdirSync(outputDir, { recursive: true });
fs.writeFileSync(outputDir + "/" + name.slice(0, -3) + ".out", data.subarray(outPos));
