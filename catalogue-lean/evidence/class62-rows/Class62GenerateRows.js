const fs = require("node:fs");
const path = require("node:path");

const [axisArg, firstArg, countArg] = process.argv.slice(2);
const axis = Number(axisArg);
const first = Number(firstArg);
const count = Number(countArg);
if (!Number.isInteger(axis) || axis < 0 || axis >= 10 ||
    !Number.isInteger(first) || first < 0 || first >= 59 ||
    !Number.isInteger(count) || count < 1 || first + count > 59) {
  throw new Error("Usage: node .lake/Class62GenerateRows.js axial-index first-local-row count");
}

const tablePath = path.join(process.cwd(), "PeriodicAcoustic", "Class62IntegerGroupTable.lean");
const table = fs.readFileSync(tablePath, "utf8").replace(/\r\n/g, "\n");
const blocks = new Map();
for (const block of table.matchAll(/^  \| (\d) => \[\n([\s\S]*?)\n  \]/gm)) {
  const groups = [];
  for (const row of block[2].split("\n")) {
    const group = row.trim().match(/^\(\(\((-?\d+),(-?\d+)\),\((-?\d+),(-?\d+)\),(-?\d+)\),\[(.*)\]\),?$/);
    if (!group || Number(group[1]) !== Number(block[1]) - 5 || Number(group[2]) !== 0) {
      throw new Error("Unexpected exact group row " + row);
    }
    const slots = [...group[6].matchAll(/\((-?\d+),\((-?\d+),(-?\d+)\)\)/g)]
      .map(match => match.slice(1).map(BigInt));
    if (!slots.length || slots.some(([offset]) => offset < -2n || offset > 1n)) {
      throw new Error("Unexpected static slot list " + row);
    }
    groups.push(slots);
  }
  blocks.set(Number(block[1]), groups);
}
if (blocks.size !== 10 || !blocks.has(axis)) throw new Error("Incomplete exact group table");

function floorSqrt(n) {
  let upper = 1n;
  while (upper * upper <= n) upper *= 2n;
  let lower = upper / 2n;
  while (upper - lower > 1n) {
    const middle = (lower + upper) / 2n;
    if (middle * middle <= n) lower = middle;
    else upper = middle;
  }
  return lower;
}

function outwardCaps(vertical) {
  const v = BigInt(vertical);
  const denominator = (2n * v + 3n) * (2n * v + 1n) * (2n * v - 1n) * (2n * v - 3n);
  const denominatorSq = denominator * denominator;
  return blocks.get(axis).map(slots => {
    let real = 0n;
    let imaginary = 0n;
    for (const [offset, re, im] of slots) {
      const top = v - offset;
      if (-17n <= top && top <= 17n && -17n <= top - 1n && top - 1n <= 17n) continue;
      const factor = denominator / (2n * top - 1n);
      real += factor * re;
      imaginary += factor * im;
    }
    const numerator = 100n * (real * real + imaginary * imaginary);
    const root = floorSqrt(numerator / denominatorSq);
    return (root * root * denominatorSq === numerator ? root : root + 1n).toString();
  });
}

const rowProofs = [];
const branchProofs = [];
for (let j = first; j < first + count; j++) {
  const index = 63 * axis + j + 2;
  const vertical = j - 29;
  if (Math.abs(vertical) <= 15) {
    rowProofs.push(`theorem sharpenedSourceRow${index} :
    checkLocalSharpenedRow sharpenedStoredWitness ${index} = true :=
  checkLocalSharpenedRow_of_innerLowResponse ${index}
    (by decide) (by decide) (by decide +kernel)`);
  } else {
    const capList = outwardCaps(vertical).join(", ");
    rowProofs.push(`private def groups${index} : List HighStaticCappedGroup :=
  (highLocalGroupTable ⟨${axis}, by decide⟩).zip
    [${capList}]

theorem sharpenedSourceRow${index} :
    checkLocalSharpenedRow sharpenedStoredWitness ${index} = true := by
  refine checkLocalSharpenedRow_of_splitSquareCaps ${index}
    (by decide) groups${index} ?_ ?_
  · exact List.map_fst_zip (by decide +kernel)
  · decide +kernel`);
  }
  branchProofs.push(`  · exact sharpenedSourceRow${index}`);
}

const lo = 63 * axis + first + 2;
const hi = lo + count - 1;
const endpoint = `theorem sharpenedSourceRows${lo}To${hi} (j : Fin ${count}) :
    checkLocalSharpenedRow sharpenedStoredWitness (${lo} + j.val) = true := by
  fin_cases j
${branchProofs.join("\n")}`;
process.stdout.write(`import PeriodicAcoustic.Class62SplitCapChecker

/-! Literal rows of the sharpened Class62 witness. The proposed integer
caps are untrusted inputs to ordinary Lean kernel proofs. -/

namespace PeriodicAcoustic.Class62

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

${rowProofs.join("\n\n")}

${endpoint}

#print axioms sharpenedSourceRows${lo}To${hi}

end PeriodicAcoustic.Class62
`);

