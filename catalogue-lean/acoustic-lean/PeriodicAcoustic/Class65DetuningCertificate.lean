import PeriodicAcoustic.Class62SharpenedCertificate
import PeriodicAcoustic.Class65JacobiDiagonals

/-! Exact executable Class 65 detuning matrices. Only the removed
opposite-sign center edges enter the low and high errors. -/

namespace PeriodicAcoustic.Class65

open Class62

namespace DetuningRegime

def imagTenths : DetuningRegime → ℕ
  | .pointSix => 6
  | .pointSeven => 7

def momentumNormSq100 (p : DetuningRegime) (n : ℤ) : ℕ :=
  25*(2*n+1).natAbs^2+p.imagTenths^2

def forceMillion (p : DetuningRegime) (n m v : ℤ) : ℕ :=
  ceilSqrt ((10*axialVerticalCoefficientMilli (n-m) v)^2 *
    p.momentumNormSq100 n * p.momentumNormSq100 m)

def diagonalWeightMilli (p : DetuningRegime) (n : ℤ) : ℕ :=
  let i := (max n (-1-n)).toNat
  if hi : i < 5 then p.diagonalMilli ⟨i,hi⟩ else 0

def updatedLayers : DetuningRegime → ℕ
  | .pointSix => 30
  | .pointSeven => 31

def checkedLayers (p : DetuningRegime) : ℕ := p.grid.radius-2

def ratioPPM : DetuningRegime → ℕ
  | .pointSix => 990295
  | .pointSeven => 999862

def outsideRatioPPM : DetuningRegime → ℕ
  | .pointSix => 846259
  | .pointSeven => 854594

def axialMomentum (p : DetuningRegime) (n : ℤ) : GaussianRat :=
  ⟨(n : ℚ)+1/2,p.theta⟩

def axialRow (p : DetuningRegime) (i : DetuningRow) :
    List (DetuningRow × ℤ × GaussianRat) :=
  sharpenedAxialHops.map fun a =>
    let h := Class59.axialHopLabel a
    let j := (i.1-h 0,i.2-h 2)
    (j,h 1,p.axialMomentum i.1*p.axialMomentum j.1*sharpenedAxialCoefficient a)

def crossingEntry (p : DetuningRegime) (r : ℤ) : GaussianRat :=
  ⟨0,p.removedCrossing/(2*(r : ℚ)-1)⟩

private def addCoefficient (g : DetuningGrid) (i j : DetuningRow) (h : ℤ)
    (z : GaussianRat) (Y : SharpenedCoefficients) : SharpenedCoefficients :=
  if g.contains i && g.contains j then
    let key := (g.index i,g.index j,h)
    Y.insert key (Y.getD key 0 + z)
  else Y

private def addCrossingProduct (p : DetuningRegime) (i j : DetuningRow) (x : GaussianRat)
    (Y : SharpenedCoefficients) : SharpenedCoefficients := Id.run do
  let mut Y := Y
  for (k,h,a) in p.axialRow i do
    Y := addCoefficient p.grid k j (-h) (star a*x) Y
  for (k,h,a) in p.axialRow j do
    Y := addCoefficient p.grid i k h (-(x*a)) Y
  return Y

/-- Every Laurent coefficient is the sum of all products having exactly
the indicated output, input, and horizontal displacement. -/
def commutatorCoefficients (p : DetuningRegime) : SharpenedCoefficients := Id.run do
  let g := p.grid
  let mut Y : SharpenedCoefficients := {}
  for n in [0,1] do
    for r0 in List.range (g.width+1) do
      let r := (r0 : ℤ)-(g.radius : ℤ)
      if !(r.natAbs ≤ p.strip && (r-1).natAbs ≤ p.strip) then
        let i : DetuningRow := (n,r)
        let j : DetuningRow := (n-2,r-1)
        let x := p.crossingEntry r
        Y := addCrossingProduct p i j x Y
        Y := addCrossingProduct p j i (-star x) Y
  return Y

private def forceRow (p : DetuningRegime) (i : DetuningRow) : List (DetuningRow × ℕ) := do
  let n ← List.range 10
  let v ← List.range 3
  let m := (n : ℤ)-5
  let q := (v : ℤ)-1
  let b := p.forceMillion i.1 m q
  let j := (m,i.2-q)
  if b ≠ 0 && p.grid.contains j then [(j,b)] else []

private def placeSymmetric (g : DetuningGrid) (i j : DetuningRow) (v : ℕ)
    (R : DetuningSparseRows) : DetuningSparseRows :=
  if g.contains i && g.contains j then
    let a := g.index i
    let b := g.index j
    (R.modify a ((b,v) :: ·)).modify b ((a,v) :: ·)
  else R

def lowPlacement (p : DetuningRegime) (r : ℤ) (x y : ℕ) : ℕ :=
  roundUpQuotient (p.removedCrossingTenThousand*x*y)
    (100000000*p.verticalGap r*p.verticalGap (r-1))

def outsidePlacement (p : DetuningRegime) (r : ℤ) (b : ℕ) : ℕ :=
  roundUpQuotient (p.removedCrossingTenThousand*b) (100*(2*r-1).natAbs)

private def lowAndOutsideRows (p : DetuningRegime) (includeOutside : Bool) :
    DetuningSparseRows := Id.run do
  let g := p.grid
  let mut R := Array.replicate g.size []
  for n in [0,1] do
    for r0 in List.range (g.width+1) do
      let r := (r0 : ℤ)-(g.radius : ℤ)
      let i : DetuningRow := (n,r)
      let j : DetuningRow := (n-2,r-1)
      if r.natAbs ≤ p.strip && (r-1).natAbs ≤ p.strip then
        for (a,x) in p.forceRow i do
          for (b,y) in p.forceRow j do
            R := placeSymmetric g a b (p.lowPlacement r x y) R
      else if includeOutside then
        for (a,x) in p.forceRow i do
          R := placeSymmetric g a j (p.outsidePlacement r x) R
        for (b,y) in p.forceRow j do
          R := placeSymmetric g b i (p.outsidePlacement r y) R
  return R

/-- Exact rounded low-strip and cancellation-preserving high products. -/
def sparseRows (p : DetuningRegime) : DetuningSparseRows :=
  p.commutatorCoefficients.fold (fun R (i,j,_) z =>
    let v := sharpenedRoundedModulus z
    if v = 0 then R else R.modify i ((j,v) :: ·)) (p.lowAndOutsideRows false)

/-- The cancellation-free bound used on the frozen tail. -/
def freeSparseRows (p : DetuningRegime) : DetuningSparseRows := p.lowAndOutsideRows true

def detuningUpdate (p : DetuningRegime) (R : DetuningSparseRows) (x : Array ℕ) : Array ℕ :=
  x.mapIdx fun i _ =>
    let (n,r) := p.grid.row i
    let b := iterationSeedMilli n
    if r.natAbs ≤ p.updatedLayers then
      3000*b+rowResponse R x i/(100000*p.diagonalWeightMilli n)
    else 100000*b

def detuningVector (p : DetuningRegime) : Array ℕ :=
  let R := p.sparseRows
  (List.range 100).foldl (fun x _ => p.detuningUpdate R x) (gridInitial p.grid)

def interiorIndices (p : DetuningRegime) : List ℕ :=
  (List.range p.grid.size).filter fun i => (p.grid.row i).2.natAbs ≤ p.checkedLayers

def outsideIndices (p : DetuningRegime) : List ℕ :=
  (List.range p.grid.size).filter fun i => (p.grid.row i).2.natAbs == p.checkedLayers

def checkRatios (p : DetuningRegime) (R : DetuningSparseRows) (x : Array ℕ)
    (is : List ℕ) (ppm : ℕ) : Bool :=
  is.all fun i => 10*rowResponse R x i ≤ ppm*p.diagonalWeightMilli (p.grid.row i).1*x.getD i 0

def checkWitness (p : DetuningRegime) (R Rfree : DetuningSparseRows) (x : Array ℕ) : Bool :=
  x.size == p.grid.size &&
    x.all (fun v => 1758000 ≤ v) &&
    p.checkRatios R x p.interiorIndices p.ratioPPM &&
    p.checkRatios Rfree x p.outsideIndices p.outsideRatioPPM

end DetuningRegime
end PeriodicAcoustic.Class65
