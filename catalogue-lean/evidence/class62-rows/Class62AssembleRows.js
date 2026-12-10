const crypto = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");

const fields = ["row_indices", "axial_index", "count", "seconds", "memory_mib",
  "source_sha256", "log_sha256", "source", "log"];
const parseSha = p => crypto.createHash("sha256").update(fs.readFileSync(p)).digest("hex").toUpperCase();
const lines = fs.readFileSync(path.join(__dirname, "coverage.tsv"), "utf8").replace(/^\uFEFF/, "")
  .split(/\r?\n/).filter(Boolean);
if (lines.shift() !== fields.join("\t")) throw new Error("Wrong coverage header");

const covered = new Map();
for (const line of lines) {
  const row = line.split("\t");
  if (row.length !== fields.length) throw new Error("Wrong coverage row width: " + line);
  const [rowIndices, axialIndex, count, , , sourceSha, logSha, source, log] = row;
  if (path.basename(source) !== source || path.basename(log) !== log ||
      !source.endsWith(".lean") || !log.endsWith(".log")) throw new Error("Unexpected evidence paths");
  const sourcePath = path.join(__dirname, source);
  const logPath = path.join(__dirname, log);
  if (parseSha(sourcePath) !== sourceSha || parseSha(logPath) !== logSha)
    throw new Error("Changed evidence file at " + source);
  const sourceText = fs.readFileSync(sourcePath, "utf8");
  const logText = fs.readFileSync(logPath, "utf8");
  const axioms = [...logText.matchAll(/depends on axioms:\s*\[([^\]]*)\]/g)];
  const allowedAxioms = new Set(["propext", "Classical.choice", "Quot.sound"]);
  if (!axioms.length || /\b(?:warning|error)(?:\(|:)/i.test(logText) ||
      axioms.some(a => a[1].split(",").some(name => !allowedAxioms.has(name.trim()))))
    throw new Error("Missing clean standard axiom report for " + source);
  const positions = rowIndices.split(",").map(Number);
  const axis = Number(axialIndex);
  if (positions.length !== Number(count) || !Number.isInteger(axis) || axis < 0 || axis >= 10)
    throw new Error("Incorrect evidence count or axis");
  for (const index of positions) {
    const local = index - 63 * axis - 2;
    if (!Number.isInteger(index) || local < 0 || local >= 59) throw new Error("Unexpected index " + index);
    let theorem = "sharpenedSourceRow" + index;
    if (!sourceText.includes("theorem " + theorem + " :")) {
      theorem = index === 346 ? "sharpenedStoredWitness_splitLow_row346"
        : index === 364 ? "sharpenedStoredWitness_splitSquareCaps_row364" : "";
      if (!theorem || !sourceText.includes("theorem " + theorem + " :"))
        throw new Error("No literal theorem named for row " + index);
    }
    const module = path.basename(source, ".lean");
    if (!/^[A-Za-z0-9_]+$/.test(module)) throw new Error("Unsupported Lean module name " + module);
    covered.set(index, { module, theorem });
  }
}

const args = process.argv.slice(2);
const canonical = args.includes("--canonical");
const [mode = "summary", value] = args.filter(arg => arg !== "--canonical");
const modulePrefix = canonical ? "PeriodicAcoustic" : "Class62LiteralRowProofs";
if (mode === "summary") {
  const axisCounts = Array.from({ length: 10 }, (_, axis) => {
    const missing = [];
    for (let j = 0; j < 59; j++) {
      const i = 63 * axis + j + 2;
      if (!covered.has(i)) missing.push(i);
    }
    return { axial_index: axis, checked: 59 - missing.length, missing };
  });
  console.log(JSON.stringify({ checked: covered.size, required: 590, axisCounts }, null, 2));
} else if (mode === "axis") {
  const axis = Number(value);
  if (!Number.isInteger(axis) || axis < 0 || axis >= 10) throw new Error("Invalid axial index");
  const proofs = [];
  for (let j = 0; j < 59; j++) {
    const index = 63 * axis + j + 2;
    const proof = covered.get(index);
    if (!proof) throw new Error("No verified evidence for row " + index);
    proofs.push(proof);
  }
  const imports = [...new Set(proofs.map(p => p.module))]
    .map(m => "import " + modulePrefix + "." + m).join("\n");
  const branches = proofs.map(p => "  · exact " + p.theorem).join("\n");
  process.stdout.write(`${imports}

namespace PeriodicAcoustic.Class62

theorem sharpenedVerifiedAxial${axis} (j : Fin 59) :
    checkLocalSharpenedRow sharpenedStoredWitness (63 * (${axis} : ℕ) + j.val + 2) = true := by
  fin_cases j
${branches}

#print axioms sharpenedVerifiedAxial${axis}

end PeriodicAcoustic.Class62
`);
} else if (mode === "endpoint") {
  if (covered.size !== 590) throw new Error("Incomplete literal Class62 coverage");
  const imports = Array.from({ length: 10 }, (_, axis) =>
    "import " + modulePrefix + ".Class62VerifiedAxial" + axis).join("\n");
  const branches = Array.from({ length: 10 }, (_, axis) =>
    "  · exact sharpenedVerifiedAxial" + axis + " j").join("\n");
  process.stdout.write(`import PeriodicAcoustic.Class62InteriorSliceDecider
${imports}

namespace PeriodicAcoustic.Class62

theorem sharpenedInteriorRowsChecked_literal : sharpenedInteriorRowsChecked := by
  apply sharpenedInteriorRowsChecked_of_axial_slices
  intro a j
  fin_cases a
${branches}

theorem noFlatOn_sharpenedCutoff_literal :
    NoFlatOn Class49.tensor.field (Set.Ici (372664 * Real.pi^2)) :=
  noFlatOn_sharpenedCutoff_of_interior_certificate sharpenedInteriorRowsChecked_literal

#print axioms noFlatOn_sharpenedCutoff_literal

end PeriodicAcoustic.Class62
`);
} else {
  throw new Error("Expected summary, axis or endpoint");
}

