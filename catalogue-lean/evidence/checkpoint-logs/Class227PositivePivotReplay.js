// Directed Gaussian-integer interval replay for the literal Class 227 box.
const GRID = 1n << 80n;
const BANDWIDTH = 201;
const STENCILS = [
  [98, [[0,0,0,1,0], [2,0,1,1,0]]],
  [10, [[0,0,0,1,0], [0,1,0,-1,0]]],
  [5, [[0,0,0,1,0], [0,1,1,-1,0]]],
  [15, [[0,0,0,1,0], [0,1,0,-1,0], [1,1,0,1,0], [1,2,0,-1,0]]],
  [10, [[0,0,0,1,0], [0,1,0,-1,0], [1,1,1,0,-1], [1,2,1,0,1]]]
];

const key = (n, x, z) => `${n},${x},${z}`;
const labels = [];
const index = new Map();
for (let n = -7; n <= 7; n++) for (let x = -5; x <= 4; x++) for (let z = -5; z <= 4; z++) {
  if (n === 0 && (x === -1 || x === 0) && (z === -1 || z === 0)) continue;
  index.set(key(n,x,z), labels.length);
  labels.push([n,x,z]);
}
if (labels.length !== 1496) throw new Error('Incorrect comparison dimension');

function initialMatrix(eta, scale, shiftedEnergy) {
  const matrix = Array.from({length: labels.length}, () => new Map());
  function add(i, j, re, im) {
    if (i - j > BANDWIDTH) throw new Error('Incorrect half-bandwidth');
    const [previousRe, previousIm] = matrix[i].get(j) ?? [0,0];
    matrix[i].set(j, [previousRe + re, previousIm + im]);
  }
  function addSquare(entries, weight) {
    for (const [i, a, b] of entries) for (const [j, c, d] of entries) {
      if (i >= j) add(i,j,weight * (a*c+b*d),weight * (b*c-a*d));
    }
  }
  for (let i = 0; i < labels.length; i++) {
    const [n,x,z] = labels[i];
    const qx = (2*x+1)**2;
    const qz = (2*z+1)**2;
    add(i,i,(scale/50)*4*n*n + 2*scale*Math.min(qx,qz) - shiftedEnergy,0);
    const next = index.get(key(n+1,x,z));
    if (next !== undefined && qx !== qz) {
      addSquare([[i,1,0],[next,eta*Math.sign(qx-qz),0]], (scale/2)*Math.abs(qx-qz));
    }
  }
  for (let n = -7; n <= 9; n++) for (let x = -5; x <= 6; x++) for (let z = -5; z <= 5; z++) {
    for (const [weight, stencil] of STENCILS) {
      const entries = [];
      let retained = true;
      for (const [gn,gx,gz,a,b] of stencil) {
        const inputN = n-gn;
        if (inputN === 0) continue;
        const i = index.get(key(inputN,x-gx,z-gz));
        if (i === undefined) {
          retained = false;
          break;
        }
        entries.push([i,a*inputN,b*inputN]);
      }
      if (retained) addSquare(entries, (scale/50)*weight);
    }
  }
  for (const row of matrix) for (const [j,[re,im]] of row) {
    if (!Number.isSafeInteger(re) || !Number.isSafeInteger(im)) throw new Error('Non-integral input');
    if (re === 0 && im === 0) row.delete(j);
    else row.set(j, [BigInt(re)*GRID,BigInt(re)*GRID,BigInt(im)*GRID,BigInt(im)*GRID]);
  }
  return matrix;
}

function product(a,b,c,d) {
  const values = [a*c,a*d,b*c,b*d];
  let lo = values[0];
  let hi = lo;
  for (const value of values.slice(1)) {
    if (value < lo) lo = value;
    if (value > hi) hi = value;
  }
  return [lo,hi];
}

function floorDiv(n,d) { return (n < 0n ? n-d+1n : n) / d; }
function ceilDiv(n,d) { return -floorDiv(-n,d); }

function replay(eta, scale, threshold) {
  const matrix = initialMatrix(eta,scale,threshold);
  const zero = [0n,0n,0n,0n];
  let min = null;
  let width = 0n;
  let where = null;
  for (let j = 0; j < labels.length; j++) {
    const [dl,du] = matrix[j].get(j) ?? zero;
    if (dl <= 0n) throw new Error(`Nonpositive pivot ${j} at amplitude ${eta}`);
    if (min === null || dl < min) { min = dl; where = j; }
    if (du-dl > width) width = du-dl;
    const active = [];
    for (let i = j+1; i <= Math.min(labels.length-1,j+BANDWIDTH); i++) {
      if (matrix[i].has(j)) active.push(i);
    }
    function divide(l,u) {
      return [floorDiv(l,l < 0n ? dl : du),ceilDiv(u,u < 0n ? du : dl)];
    }
    for (let p = 0; p < active.length; p++) {
      const i = active[p];
      const [al,au,bl,bu] = matrix[i].get(j);
      for (let q = 0; q <= p; q++) {
        const k = active[q];
        const [cl,cu,el,eu] = matrix[k].get(j);
        const [acL,acU] = product(al,au,cl,cu);
        const [beL,beU] = product(bl,bu,el,eu);
        const [rl,ru] = divide(acL+beL,acU+beU);
        const previous = matrix[i].get(k) ?? zero;
        if (i === k) matrix[i].set(k,[previous[0]-ru,previous[1]-rl,0n,0n]);
        else {
          const [bcL,bcU] = product(bl,bu,cl,cu);
          const [aeL,aeU] = product(al,au,el,eu);
          const [il,iu] = divide(bcL-aeU,bcU-aeL);
          matrix[i].set(k,[previous[0]-ru,previous[1]-rl,previous[2]-iu,previous[3]-il]);
        }
      }
    }
  }
  return { eta, scale, threshold, min: min.toString(), where, width: width.toString() };
}

const expected = [
  [-1,500,2050,'1378730948289578978778078879','876009'],
  [1,500,2050,'1384439135268323683214410265','1149347'],
  [-1,1250,5200,'3220640896717464513004747879','2679610'],
  [1,1250,5200,'3233843188479538691726956247','3412526']
];
for (const [eta,scale,threshold,min,width] of expected) {
  const result = replay(eta,scale,threshold);
  console.log(JSON.stringify(result));
  if (result.min !== min || result.width !== width || result.where !== 851) {
    throw new Error('Replay differs from the source certificate');
  }
}
