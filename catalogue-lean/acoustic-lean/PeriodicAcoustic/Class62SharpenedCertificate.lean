import PeriodicAcoustic.Class59AxialHopData
import PeriodicAcoustic.Class62PreliminaryRounding
import PeriodicAcoustic.RationalComplexFourier

/-! Exact high-row certificate for the sharpened Class 62 detuning comparison.
The two products in the commutator are added as Gaussian rationals at
each horizontal frequency before any upward rounding. -/

namespace PeriodicAcoustic.Class62

open Class59

/-- Nonzero axial Fourier frequencies, with the constant term first. -/
def sharpenedAxialHops : List AxialHop :=
  none :: (List.finRange 9).flatMap (fun j => [some (j,false), some (j,true)])

/-- The Gaussian-rational coefficients on the stored Class 49 frequencies. -/
def sharpenedAxialCoefficient : AxialHop → GaussianRat
  | none => ⟨33/20,0⟩
  | some (j,neg) =>
    let z : GaussianRat :=
      ⟨(![-60,-5,30,-15,-15,0,0,0,98] j : ℚ)/200,
        (![0,0,0,0,0,-20,10,10,0] j : ℚ)/200⟩
    if neg then star z else z

def sharpenedAxialMomentum (n : ℤ) : GaussianRat := ⟨(n : ℚ)+1/2,7/10⟩

/-- One axial operator row as input label, horizontal shift, and coefficient. -/
def sharpenedAxialRow (p : DetuningRow) : List (DetuningRow × ℤ × GaussianRat) :=
  sharpenedAxialHops.map fun a =>
    let f := axialHopLabel a
    let q := (p.1-f 0,p.2-f 2)
    (q,f 1,sharpenedAxialMomentum p.1 * sharpenedAxialMomentum q.1 *
      sharpenedAxialCoefficient a)

/-- Forward entry of the skew-adjoint detuned-edge operator. -/
def sharpenedCrossingEntry (n r : ℤ) : GaussianRat :=
  let d := (2*(r : ℚ)-1)
  if n = -1 ∨ n = 2 then ⟨147/(100*d),0⟩ else ⟨0,217/(250*d)⟩

/-- An exact coefficient is keyed by its output row, input row, and horizontal shift. -/
abbrev SharpenedCoefficients := Std.HashMap (ℕ × ℕ × ℤ) GaussianRat

/-- Add one Gaussian Laurent coefficient when both endpoints are in the principal grid. -/
def addSharpenedCoefficient (g : DetuningGrid) (p q : DetuningRow) (h : ℤ)
    (z : GaussianRat) (Y : SharpenedCoefficients) : SharpenedCoefficients :=
  if g.contains p && g.contains q then
    let key := (g.index p,g.index q,h)
    Y.insert key (Y.getD key 0 + z)
  else Y

/-- Accumulate the two products arising from a single oriented detuned edge. -/
def addOrientedCrossing (g : DetuningGrid) (i j : DetuningRow)
    (x : GaussianRat) (Y : SharpenedCoefficients) : SharpenedCoefficients := Id.run do
  let mut Y := Y
  for (p,h,a) in sharpenedAxialRow i do
    Y := addSharpenedCoefficient g p j (-h) (star a*x) Y
  for (q,h,a) in sharpenedAxialRow j do
    Y := addSharpenedCoefficient g i q h (-(x*a)) Y
  return Y

/-- Principal restriction of the Laurent coefficients of A*X − XA.
An intermediate label can lie one layer beyond the principal restriction. -/
def sharpenedCommutatorCoefficients (g : DetuningGrid) : SharpenedCoefficients := Id.run do
  let mut Y : SharpenedCoefficients := {}
  for n0 in List.range 4 do
    let n := (n0 : ℤ)-1
    for r0 in List.range (g.width+1) do
      let r := (r0 : ℤ)-(g.radius : ℤ)
      if !(r.natAbs ≤ g.strip && (r-1).natAbs ≤ g.strip) then
        let i : DetuningRow := (n,r)
        let j : DetuningRow := (n-2,r-1)
        let x := sharpenedCrossingEntry n r
        Y := addOrientedCrossing g i j x Y
        Y := addOrientedCrossing g j i (-star x) Y
  return Y

/-- Upward rounding of the modulus of one combined Gaussian-rational coefficient. -/
def sharpenedRoundedModulus (z : GaussianRat) : ℕ :=
  let q := z.re^2+z.im^2
  ceilSqrt (roundUpQuotient (10^16*q.num.toNat) q.den)

private def sharpenedForceRow (g : DetuningGrid) (p : DetuningRow) :
    List (DetuningRow × ℕ) := do
  let n ← List.range 10
  let v ← List.range 3
  let m := (n : ℤ)-5
  let q := (v : ℤ)-1
  let b := forceEntryMillion p.1 m q
  let out := (m,p.2-q)
  if b ≠ 0 && g.contains out then [(out,b)] else []

/-- Unchanged low-strip products, followed by the combined rounded high coefficients.
Coefficients at different horizontal shifts remain separate until the row sum. -/
def sharpenedSparseRows (g : DetuningGrid) : DetuningSparseRows := Id.run do
  let mut R := Array.replicate g.size []
  for n0 in List.range 4 do
    let n := (n0 : ℤ)-1
    for r0 in List.range (g.width+1) do
      let r := (r0 : ℤ)-(g.radius : ℤ)
      if r.natAbs ≤ g.strip && (r-1).natAbs ≤ g.strip then
        for (p,x) in sharpenedForceRow g (n,r) do
          for (q,y) in sharpenedForceRow g (n-2,r-1) do
            let i := g.index p
            let j := g.index q
            let v := lowStripPlacement g n r x y
            R := (R.modify i ((j,v) :: ·)).modify j ((i,v) :: ·)
  return (sharpenedCommutatorCoefficients g).fold (fun R (i,j,_) z =>
    let v := sharpenedRoundedModulus z
    if v = 0 then R else R.modify i ((j,v) :: ·)) R

def sharpenedGrid : DetuningGrid := ⟨31,17,293⟩

def sharpenedRows : DetuningSparseRows := sharpenedSparseRows sharpenedGrid

/-- Ninety simultaneous updates, with all layers from 26 outward fixed. -/
def sharpenedVector : Array ℕ :=
  (List.range 90).foldl (fun x _ => gridUpdate sharpenedGrid sharpenedRows 25 x)
    (gridInitial sharpenedGrid)

def sharpenedFreeRows : DetuningSparseRows := preliminarySparseRows sharpenedGrid

def sharpenedInteriorIndices : List ℕ :=
  (List.range sharpenedGrid.size).filter fun i => (sharpenedGrid.row i).2.natAbs ≤ 29

def sharpenedFarIndices : List ℕ :=
  (List.range sharpenedGrid.size).filter fun i => (sharpenedGrid.row i).2.natAbs == 29

def checkSharpenedWeights (x : Array ℕ) : Bool :=
  x.size == sharpenedGrid.size && x.all (fun v => 1685957 ≤ v)

def checkSharpenedRatios (R : DetuningSparseRows) (x : Array ℕ)
    (is : List ℕ) (ppm : ℕ) : Bool :=
  is.all fun i =>
    10*rowResponse R x i ≤ ppm*signedWeightMilli (sharpenedGrid.row i).1*x.getD i 0

/-- The three source checks, using the same array of weights in all three. -/
def checkSharpenedWitness (R Rfree : DetuningSparseRows) (x : Array ℕ) : Bool :=
  checkSharpenedWeights x &&
    checkSharpenedRatios R x sharpenedInteriorIndices 989344 &&
    checkSharpenedRatios Rfree x sharpenedFarIndices 754953

end PeriodicAcoustic.Class62
