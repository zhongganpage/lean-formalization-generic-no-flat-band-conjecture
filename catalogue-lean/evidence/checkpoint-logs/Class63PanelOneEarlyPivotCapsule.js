const fs = require('node:fs');

const denominator = 3344640000n;
const scale = 1n << 208n;
const scaleSquared = scale * scale;
const coefficients = Array.from({ length: 8 }, () => []);
const input = fs.readFileSync('.lake/Class63CoefficientExport-round46.log', 'utf8');
for (const line of input.split(/\r?\n/)) {
  const match = line.match(/^(?:.*?info:\s*)?C\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s+(\d+)\s+(-?\d+)\s+(\d+)\s*$/);
  if (!match) continue;
  const [, i, j, a, b, rn, rd, xn, xd] = match;
  const r = BigInt(rn) * denominator;
  const x = BigInt(xn) * denominator;
  if (r % BigInt(rd) || x % BigInt(xd)) throw Error('nonintegral source coefficient');
  coefficients[Number(i)].push([Number(j), Number(a), Number(b), r / BigInt(rd), x / BigInt(xd)]);
}
if (coefficients.some(row => !row.length)) throw Error('missing coefficient data');

const panels = [
  [718, 798, 0, 1, 25, 2525, 624, 312, [38760, 6550]],
  [798, 878, 1, 0, 25, 2525, 624, 312, [28540, 8000]],
  [878, 918, 1, 0, 32, 3425, 832, 416, [2330, 447]],
  [918, 998, 1, 1, 32, 3250, 768, 384, [64150, 679]],
  [998, 1078, 1, 1, 32, 3250, 768, 384, [64230, 1667]],
  [1078, 1158, 0, 0, 32, 3400, 808, 404, [66270, 3200]],
  [1158, 1238, 0, 0, 32, 3400, 808, 404, [58760, 4000]],
];

function floor(a, b) {
  if (b < 0n) return floor(-a, -b);
  return a >= 0n ? a / b : (a - b + 1n) / b;
}

function ceil(a, b) { return -floor(-a, b); }
const zero = [0n, 0n];
const rectangleZero = [zero, zero];
const sum = (a, b) => [a[0] + b[0], a[1] + b[1]];
const sub = (a, b) => [a[0] - b[1], a[1] - b[0]];
const flip = a => [-a[1], -a[0]];
const conj = z => [z[0], flip(z[1])];
const box = (a, b) => [floor(a * scale, b), ceil(a * scale, b)];
const divisor = a => [floor(scaleSquared, a[1]), ceil(scaleSquared, a[0])];

function mul(a, b) {
  if ((a[0] === 0n && a[1] === 0n) || (b[0] === 0n && b[1] === 0n)) return zero;
  const aa = a[0] * b[0];
  const ab = a[0] * b[1];
  const ba = a[1] * b[0];
  const bb = a[1] * b[1];
  const lo1 = aa < ab ? aa : ab;
  const lo2 = ba < bb ? ba : bb;
  const hi1 = aa > ab ? aa : ab;
  const hi2 = ba > bb ? ba : bb;
  return [floor(lo1 < lo2 ? lo1 : lo2, scale), ceil(hi1 > hi2 ? hi1 : hi2, scale)];
}

function mulRect(a, b) {
  return [sub(mul(a[0], b[0]), mul(a[1], b[1])), sum(mul(a[0], b[1]), mul(a[1], b[0]))];
}

const key = (r, a, b) => `${r},${a},${b}`;

function prepare(panel) {
  const [l, u, b1, b2, cap, next, card] = panel;
  const labels = [];
  for (let a = -7; a <= 7; a++) {
    for (let b = -7; b <= 7; b++) {
      const h4 = (2 * a + b1) ** 2 + (2 * b + b2) ** 2;
      if (h4 <= 4 * cap) for (let r = 0; r < 8; r++) labels.push({ r, a, b, h4 });
    }
  }
  labels.sort((x, y) => y.h4 - x.h4 || x.r - y.r || x.a - y.a || x.b - y.b);
  if (labels.length !== card) throw Error('disk rank differs');
  const indices = new Map(labels.map((x, i) => [key(x.r, x.a, x.b), i]));
  const base = Array.from({ length: card }, () => new Map());
  const gram = Array.from({ length: card }, () => new Map());
  const external = new Map();
  const graph = Array.from({ length: card }, () => new Set());
  const link = (i, j) => { if (i !== j) { graph[i].add(j); graph[j].add(i); } };

  for (const [i, x] of labels.entries()) {
    for (const [r, a, b, re, im] of coefficients[x.r]) {
      const k = key(r, x.a - a, x.b - b);
      const j = indices.get(k);
      if (j === undefined) {
        if (!external.has(k)) external.set(k, []);
        external.get(k).push([i, re, im]);
      } else {
        link(i, j);
        if (i >= j) base[i].set(j, [re, im]);
      }
    }
    const other = indices.get(key(x.r ^ 4, x.a, x.b));
    link(i, other);
    if (i >= other) {
      const old = base[i].get(other) || zero;
      const free = (BigInt(l + u) * denominator) / 200n - (BigInt(x.h4) * denominator) / 4n;
      base[i].set(other, [old[0] + free, old[1]]);
    }
  }

  for (const targets of external.values()) {
    for (const [at, [i, ar, ai]] of targets.entries()) {
      for (let k = 0; k <= at; k++) {
        const [j, br, bi] = targets[k];
        if (i < j) throw Error('external targets incorrectly ordered');
        link(i, j);
        const old = gram[i].get(j) || zero;
        gram[i].set(j, [old[0] + ar * br + ai * bi, old[1] + ai * br - ar * bi]);
      }
    }
  }
  const signs = [-1n, 1n];
  const dd = BigInt(next - u - 1500);
  const fullDenominator = denominator * denominator * dd;
  const radius = BigInt(u - l) * denominator / 200n;
  return { graph, labels, entries(sign) {
    return graph.map((neighbors, i) => new Map([...neighbors, i].filter(j => j <= i).map(j => {
      const [xr, xi] = base[i].get(j) || zero;
      const [gr, gi] = gram[i].get(j) || zero;
      const re = (xr + (i === j ? signs[sign] * radius : 0n)) * denominator * dd + signs[sign] * 100n * gr;
      const im = xi * denominator * dd + signs[sign] * 100n * gi;
      return [j, [box(re, fullDenominator), box(im, fullDenominator)]];
    })));
  } };
}

function execute(graphTemplate, matrix) {
  const graph = graphTemplate.map(x => new Set(x));
  const active = new Set(matrix.keys());
  const lookup = (i, j) => i >= j ? (matrix[i].get(j) || rectangleZero) : conj(matrix[j].get(i) || rectangleZero);
  let negative = 0;
  let min = null;
  let pos = 0;
  for (let step = 0; step < matrix.length; step++) {
    let pivot = -1;
    let degree = Infinity;
    for (const i of active) {
      if (graph[i].size < degree) { pivot = i; degree = graph[i].size; }
    }
    const p = lookup(pivot, pivot)[0];
    const abs = p[0] > 0n ? p[0] : -p[1];
    if (abs <= 0n) return { step, pivot, negative, zero: true };
    if (p[1] < 0n) negative++;
    if (min === null || abs < min) { min = abs; pos = step; }
    const inverse = divisor(p);
    const neighbors = [...graph[pivot]].sort((a, b) => a - b);
    const column = neighbors.map(i => lookup(i, pivot));
    const row = column.map(conj);
    for (const [at, i] of neighbors.entries()) {
      const left = [mul(column[at][0], inverse), mul(column[at][1], inverse)];
      for (let k = 0; k <= at; k++) {
        const j = neighbors[k];
        const current = matrix[i].get(j) || rectangleZero;
        const update = mulRect(left, row[k]);
        matrix[i].set(j, [sub(current[0], update[0]), i === j ? zero : sub(current[1], update[1])]);
        if (i !== j) { graph[i].add(j); graph[j].add(i); }
      }
      graph[i].delete(pivot);
    }
    active.delete(pivot);
  }
  return { negative, min, step: pos };
}

function pivotOrder(graphTemplate) {
  const graph = graphTemplate.map(x => new Set(x));
  const active = new Set(graph.keys());
  const order = [];
  while (active.size) {
    let pivot = -1;
    let degree = Infinity;
    for (const i of active) {
      if (graph[i].size < degree) { pivot = i; degree = graph[i].size; }
    }
    order.push(pivot);
    const neighbors = [...graph[pivot]];
    for (const [offset, i] of neighbors.entries()) {
      for (const j of neighbors.slice(offset + 1)) { graph[i].add(j); graph[j].add(i); }
      graph[i].delete(pivot);
    }
    active.delete(pivot);
  }
  return order;
}


const k=Number(process.argv[2]);
if(!Number.isInteger(k)||k<2||k>=12)throw Error('Expected a pivot index from 2 through 11');
const prepared=prepare(panels[0]);
const order=JSON.parse(fs.readFileSync('.lake/Class63PivotOrderData.json','utf8'))[0];
const w=JSON.parse(fs.readFileSync('.lake/Class63PanelOneFullFirstPivotRows.json','utf8'));
const old=w.old.map(row=>new Map(row.map(([j,z])=>[j,z.map(part=>part.map(BigInt))])));
for(let j=0;j<k;++j)if(old[k].has(j))throw Error('The proposed pivot has an earlier crossing');
const s=order[k], label=prepared.labels[s], p=old[k].get(k)[0], inv=divisor(p);
const col=old.flatMap((row,i)=>i>=k&&row.has(k)?[[i,row.get(k)]]:[]);
const rows=col.map(([i])=>i).filter(i=>i>k);
if(rows.length!==28||rows.some(i=>i<12))throw Error('Unexpected early pivot support');
const bySource=Array(order.length).fill(null);
for(const [i,z] of col)bySource[order[i]]=z;
const vals=new Map(col);
const changes=rows.flatMap(i=>rows.filter(j=>j<=i).map(j=>{
 const left=[mul(vals.get(i)[0],inv),mul(vals.get(i)[1],inv)];
 return [i,j,mulRect(left,conj(vals.get(j)))];
}));
const record={k,n:624,sourceRank:s,label,p,col,rows,changes};
const rect=z=>`⟨⟨${z[0][0]},${z[0][1]}⟩,⟨${z[1][0]},${z[1][1]}⟩⟩`;
const original=fs.readFileSync('PeriodicAcoustic/Class63PanelOneActualSecondPivotReplay.lean','utf8');
const seg=(a,b)=>{const x=original.indexOf(a),y=original.indexOf(b,x+1);if(x<0||y<0)throw Error('Missing proof segment '+a);return original.substring(x,y);};
const rename=s=>s.replaceAll('panelOneSecond',`earlyPivot${k}`).replaceAll('PanelOneSecond',`EarlyPivot${k}`);
let verify=rename(seg('private theorem panelOneSecondCorrectionKeys_eq','private def checkPanelOneSecondPackedColumnBlock'));
verify=verify.replaceAll('pivotCorrectionKeys208 624 1',`pivotCorrectionKeys208 624 ${k}`)
 .replaceAll('checkRecordedPivotCorrections208 624 1',`checkRecordedPivotCorrections208 624 ${k}`)
 .replace(`= 1 :: earlyPivot${k}CorrectionRows`,`= ${k} :: earlyPivot${k}CorrectionRows`)
 .replace('(hi : 1 < i)',`(hi : ${k} < i)`);
const out=`import PeriodicAcoustic.Class63IndependentPivotPrefix208
import PeriodicAcoustic.Class63PanelOneCheckedSourceLabels
import PeriodicAcoustic.Class63InteriorColumnRecord208

namespace PeriodicAcoustic.Class63.Dyadic208

open Class52 Class52.IntervalReplay

private def thisPivot : Fin (windowRow 0).liftSize := ⟨${k},by decide⟩

private def thisPivotLabel : FiniteLiftIndex (windowRow 0) :=
  ((${label.r>=4},${label.r%4}),⟨![(${label.a} : ℤ),${label.b}],(mem_transverseDisk_iff 0 _).mpr (by
    norm_num [transverseEnergyQ,windowRow])⟩)

set_option maxRecDepth 4200 in
set_option maxHeartbeats 1400000 in
private theorem thisPivotLabel_eq : presetLiftLabel 0 thisPivot = thisPivotLabel := by
  have hOrdinal : (presetPivotOrdinal 0 thisPivot).val = ${s} := by decide +kernel
  have hFind := panelOneTypedPresetLookup thisPivot
  rw [hOrdinal] at hFind
  have hRaw : panelOneTypedSourceLabels[${s}]? = some thisPivotLabel := by rfl
  rw [hRaw] at hFind
  exact (Option.some.inj hFind).symm

set_option maxRecDepth 4200 in
set_option maxHeartbeats 1800000 in
private theorem thisPivot_emptyExterior :
    prunedExteriorCoeffs liftCoefficientTable (windowRow 0) (presetLiftLabel 0 thisPivot) = ∅ := by
  rw [thisPivotLabel_eq,← Finset.card_eq_zero,prunedExteriorCoeffs_card_eq_source]
  decide +kernel

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2200000 in
private def earlyPivot${k}ValuesInSourceOrder : List DyadicComplexRect := [
${bySource.map(z=>`  ${z?rect(z):"zeroRect"}`).join(',\n')}]

private def earlyPivot${k}RecordedColumnAt (a : Fin (windowRow 0).liftSize) : DyadicComplexRect :=
  (earlyPivot${k}ValuesInSourceOrder[(presetPivotOrdinal 0 a).val]?).getD zeroRect

private def checkThisInteriorColumnBlock (b : ℕ) : Bool :=
  checkInteriorColumnBlock208 (windowRow 0) false thisPivotLabel panelOneTypedSourceLabels
    earlyPivot${k}ValuesInSourceOrder b

${Array.from({length:26},(_,b)=>`set_option maxRecDepth 6500 in
set_option maxHeartbeats 2500000 in
private theorem thisInteriorColumnBlock${b} : checkThisInteriorColumnBlock ${b} = true := by
  decide +kernel`).join('\n\n')}

private theorem thisInteriorColumnBlocks (b : ℕ) (hb : b<26) :
    checkThisInteriorColumnBlock b = true := by
  interval_cases b
${Array.from({length:26},(_,b)=>`  · exact thisInteriorColumnBlock${b}`).join('\n')}

set_option maxRecDepth 6500 in
private theorem thisValuesLength : earlyPivot${k}ValuesInSourceOrder.length = (windowRow 0).liftSize := by rfl

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2200000 in
private theorem thisInitialColumn_lookup (a : Fin (windowRow 0).liftSize) (ha : ${k} ≤ a.val) :
    lookup (presetInitial208 0 false) a.val ${k} = earlyPivot${k}RecordedColumnAt a := by
  apply presetInitial208_lookup_of_checkedInteriorColumn 0 false
    (labels := panelOneTypedSourceLabels) (values := earlyPivot${k}ValuesInSourceOrder) a thisPivot ha
    panelOneTypedSourceLabels_check thisValuesLength thisPivotLabel_eq thisPivot_emptyExterior
  intro b hb
  change checkThisInteriorColumnBlock b = true
  change 24*b<624 at hb
  exact thisInteriorColumnBlocks b (by omega)

private def earlyPivot${k}CorrectionRows : List ℕ := [${rows.join(',')}]

private def earlyPivot${k}PackedPivotColumn : List (ℕ × DyadicComplexRect) := [
${col.map(([i,z])=>`  (${i},${rect(z)})`).join(',\n')}]

def earlyPivot${k}PackedPivotValue (i : ℕ) : DyadicComplexRect :=
  (earlyPivot${k}PackedPivotColumn.lookup i).getD zeroRect

def earlyPivot${k}RecordedPivotCorrections : Cached208Entries := [
${changes.map(([i,j,z])=>`  ((${i},${j}),${rect(z)})`).join(',\n')}]

private def earlyPivot${k}PackedPivot : DyadicInterval := ⟨${p[0]},${p[1]}⟩

private def checkEarlyPivot${k}CorrectionRow (i : ℕ) : Bool :=
  (earlyPivot${k}RecordedPivotCorrections.filter fun e => decide (e.1.1=i)).all fun e =>
    decide (e.2 = pivotCorrection208 earlyPivot${k}PackedPivotValue earlyPivot${k}PackedPivot e.1.1 e.1.2)

${rows.map(i=>`set_option maxRecDepth 6500 in
set_option maxHeartbeats 1800000 in
private theorem checkEarlyPivot${k}CorrectionRow${i} : checkEarlyPivot${k}CorrectionRow ${i} = true := by
  decide +kernel`).join('\n\n')}

private theorem checkEarlyPivot${k}CorrectionRows (i : ℕ) (hi : i ∈ earlyPivot${k}CorrectionRows) :
    checkEarlyPivot${k}CorrectionRow i = true := by
  simp only [earlyPivot${k}CorrectionRows,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with ${rows.map(()=>"rfl").join(" | ")}
${rows.map(i=>`  · exact checkEarlyPivot${k}CorrectionRow${i}`).join('\n')}

${verify}
${rename(seg('private def checkPanelOneSecondPackedColumnBlock','private def panelOneFirstPivot'))}

def panelOneEarlyPivot${k} : RecordedPivot208 :=
  ⟨earlyPivot${k}PackedPivotValue,earlyPivot${k}PackedPivot,earlyPivot${k}CorrectionRows,
    earlyPivot${k}RecordedPivotCorrections⟩

theorem panelOneEarlyPivot${k}_column (i : ℕ) (hki : ${k} ≤ i) (hi : i < 624) :
    lookup (presetInitial208 0 false) i ${k} = panelOneEarlyPivot${k}.column i := by
  let a : Fin (windowRow 0).liftSize := ⟨i,hi⟩
  exact (thisInitialColumn_lookup a hki).trans (earlyPivot${k}RecordedColumnAt_eq_packed a)

theorem panelOneEarlyPivot${k}_support (i : ℕ) (hi : ${k} < i) :
    i ∈ panelOneEarlyPivot${k}.activeRows ↔ panelOneEarlyPivot${k}.column i ≠ zeroRect :=
  earlyPivot${k}PackedPivotSupport i hi

theorem panelOneEarlyPivot${k}_check :
    checkRecordedPivotCorrections208 624 ${k} panelOneEarlyPivot${k}.column panelOneEarlyPivot${k}.pivot
      panelOneEarlyPivot${k}.activeRows panelOneEarlyPivot${k}.corrections = true :=
  earlyPivot${k}RecordedPivotCorrections_check

private theorem earlyPivot${k}PackedKeysAbove :
    (earlyPivot${k}PackedPivotColumn.map Prod.fst).all (fun j => decide (j=${k} ∨ 12≤j)) = true := by
  decide +kernel

theorem panelOneEarlyPivot${k}_zero_before_twelve {j : ℕ} (hj : j<12) (hne : j≠${k}) :
    panelOneEarlyPivot${k}.column j = zeroRect := by
  change earlyPivot${k}PackedPivotValue j = zeroRect
  unfold earlyPivot${k}PackedPivotValue
  cases h : earlyPivot${k}PackedPivotColumn.lookup j with
  | none => rfl
  | some z =>
    have hm : (j,z) ∈ earlyPivot${k}PackedPivotColumn := by
      obtain ⟨before,after,hEq,_⟩ := List.lookup_eq_some_iff.mp h
      rw [hEq]
      simp
    have hk : j = ${k} ∨ 12 ≤ j := of_decide_eq_true
      (List.all_eq_true.mp earlyPivot${k}PackedKeysAbove j (List.mem_map.mpr ⟨(j,z),hm,rfl⟩))
    omega

end PeriodicAcoustic.Class63.Dyadic208
`;
fs.writeFileSync(`PeriodicAcoustic/Class63PanelOneEarlyPivot${k}.lean`,out);
fs.writeFileSync(`.lake/Class63PanelOneEarlyPivot${k}Certificate.json`,
  JSON.stringify(record,(_k,v)=>typeof v==='bigint'?v.toString():v)+'\n');
process.stdout.write(JSON.stringify({pivotIndex:k,sourceRank:s,gap:rows.length,
  corrections:changes.length,leanBytes:Buffer.byteLength(out,'utf8')})+'\n');
