// Propose a sparse dyadic Gram factor in floating point, then verify the
// entire residual in integer arithmetic. No claim depends on the proposal's
// floating point accuracy.
const grid = 32768n;
const shift = 64n;
const denominator = grid * grid;
const stencils = [
  [98, [[0,0,0,1,0],[2,0,1,1,0]]],
  [10, [[0,0,0,1,0],[0,1,0,-1,0]]],
  [5, [[0,0,0,1,0],[0,1,1,-1,0]]],
  [15, [[0,0,0,1,0],[0,1,0,-1,0],[1,1,0,1,0],[1,2,0,-1,0]]],
  [10, [[0,0,0,1,0],[0,1,0,-1,0],[1,1,1,0,-1],[1,2,1,0,1]]]
];

const labels = [];
const slots = new Map();
const key = (n, x, z) => 100 * (n + 7) + 10 * (x + 5) + z + 5;
for (let n = -7; n <= 7; n++) {
  for (let x = -5; x <= 4; x++) {
    for (let z = -5; z <= 4; z++) {
      if (n === 0 && (x === -1 || x === 0) && (z === -1 || z === 0)) continue;
      slots.set(key(n, x, z), labels.length);
      labels.push([n, x, z]);
    }
  }
}
const size = labels.length;
if (size !== 1496) throw new Error('Unexpected core size');

function slot(n, x, z) {
  if (n < -7 || n > 7 || x < -5 || x > 4 || z < -5 || z > 4) return undefined;
  return slots.get(key(n, x, z));
}

function exactMatrix(sign) {
  const matrix = Array.from({ length: size }, () => new Map());
  function add(i, j, re, im) {
    const [a, b] = matrix[i].get(j) ?? [0n, 0n];
    if (a + re || b + im) matrix[i].set(j, [a + re, b + im]);
    else matrix[i].delete(j);
  }
  function addGram(weight, amplitudes) {
    for (const [i, a, b] of amplitudes) for (const [j, c, d] of amplitudes) {
      add(i, j, weight * (a * c + b * d), weight * (a * d - b * c));
    }
  }
  for (const [i, [n, x, z]] of labels.entries()) {
    const qx = BigInt(2 * x + 1) ** 2n;
    const qz = BigInt(2 * z + 1) ** 2n;
    add(i, i, 100n * BigInt(n) ** 2n + 2500n * (qx < qz ? qx : qz) - 5200n, 0n);
    const earlier = slot(n - 1, x, z);
    const difference = qx - qz;
    if (earlier !== undefined && difference !== 0n) {
      const positive = difference > 0n;
      addGram(625n * (positive ? difference : -difference),
        [[i, 1n, 0n], [earlier, positive ? sign : -sign, 0n]]);
    }
  }
  for (let n = -7; n <= 9; n++) {
    for (let x = -5; x <= 6; x++) {
      for (let z = -5; z <= 5; z++) {
        for (const [weight, offsets] of stencils) {
          const amplitudes = [];
          let retained = true;
          for (const [dn, dx, dz, re, im] of offsets) {
            if (n === dn) continue;
            const j = slot(n - dn, x - dx, z - dz);
            if (j === undefined) {
              retained = false;
              break;
            }
            amplitudes.push([j, BigInt(n - dn) * BigInt(re), BigInt(n - dn) * BigInt(im)]);
          }
          if (retained) addGram(25n * BigInt(weight), amplitudes);
        }
      }
    }
  }
  return matrix;
}

function propose(matrix) {
  const residual = matrix.map((row, i) => {
    const copy = new Map([...row].map(([j, [re, im]]) => [j, [Number(re), Number(im)]]));
    copy.set(i, [(copy.get(i)?.[0] ?? 0) - Number(shift), 0]);
    return copy;
  });
  const eliminated = new Uint8Array(size);
  const columns = [];
  for (let k = 0; k < size; k++) {
    let pivot = -1;
    for (let j = 0; j < size; j++) {
      if (!eliminated[j] && (pivot === -1 || residual[j].size < residual[pivot].size)) pivot = j;
    }
    eliminated[pivot] = 1;
    const diagonal = Math.sqrt(residual[pivot].get(pivot)[0]);
    if (!Number.isFinite(diagonal) || diagonal === 0) throw new Error('Factor proposal failed');
    const active = [];
    for (const [j] of residual[pivot]) {
      if (j === pivot) continue;
      const [re, im] = residual[j].get(pivot);
      active.push([j, re / diagonal, im / diagonal]);
      residual[j].delete(pivot);
    }
    active.sort((a, b) => a[0] - b[0]);
    for (const [i, a, b] of active) for (const [j, c, d] of active) {
      if (j > i) break;
      const [re, im] = residual[i].get(j) ?? [0, 0];
      const nextRe = re - a * c - b * d;
      const nextIm = i === j ? 0 : im - b * c + a * d;
      residual[i].set(j, [nextRe, nextIm]);
      if (i !== j) residual[j].set(i, [nextRe, -nextIm]);
    }
    residual[pivot].clear();
    columns.push([[pivot, diagonal, 0], ...active]
      .filter(([, re, im]) => Math.hypot(re, im) >= 0.002)
      .map(([j, re, im]) => [j, BigInt(Math.round(Number(grid) * re)),
        BigInt(Math.round(Number(grid) * im))])
      .filter(([, re, im]) => re || im));
  }
  return columns;
}

function check(matrix, columns) {
  const residual = matrix.map((row, i) => {
    const copy = new Map();
    for (const [j, [re, im]] of row) if (j <= i) copy.set(j, [denominator * re, denominator * im]);
    copy.set(i, [(copy.get(i)?.[0] ?? 0n) - shift * denominator, 0n]);
    return copy;
  });
  let products = 0;
  let factorEntries = 0;
  for (const column of columns) {
    factorEntries += column.length;
    for (const [i, a, b] of column) for (const [j, c, d] of column) {
      if (j > i) continue;
      const [re, im] = residual[i].get(j) ?? [0n, 0n];
      residual[i].set(j, [re - a * c - b * d, im - b * c + a * d]);
      products++;
    }
  }
  const absolute = x => x < 0n ? -x : x;
  const rowSums = Array(size).fill(0n);
  for (const [i, row] of residual.entries()) for (const [j, [re, im]] of row) {
    if (i === j && im !== 0n) throw new Error('Residual must be Hermitian');
    const magnitude = absolute(re) + absolute(im);
    rowSums[i] += magnitude;
    if (i !== j) rowSums[j] += magnitude;
  }
  let maximumRow = 0;
  for (let i = 1; i < size; i++) if (rowSums[i] > rowSums[maximumRow]) maximumRow = i;
  if (rowSums[maximumRow] >= shift * denominator) throw new Error('Residual check failed');
  return {
    dimension: size, factorEntries, products, grid: grid.toString(), shift: shift.toString(),
    maximumRow: labels[maximumRow], rowBoundTicks: rowSums[maximumRow].toString(),
    rowBoundDenominator: denominator.toString(),
    lowerScaledEigenvalueNumerator: (shift * denominator - rowSums[maximumRow]).toString()
  };
}

for (const sign of [-1n, 1n]) {
  const matrix = exactMatrix(sign);
  const columns = propose(matrix);
  console.log(JSON.stringify({ sign: Number(sign), ...check(matrix, columns) }));
}
