import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt

/-! Exact coefficients and sparse integer iteration for Class 62, Step 3.
The force values use the 10⁻⁶ grid, while matrix and trial vector values
use the 10⁻⁸ grid. -/

namespace PeriodicAcoustic.Class62

/-- Round an integer square root upward, retaining an exact square. -/
def ceilSqrt (n : ℕ) : ℕ :=
  let k := Nat.sqrt n
  if k^2 = n then k else k+1

theorem le_ceilSqrt_sq (n : ℕ) : n ≤ ceilSqrt n ^ 2 := by
  change n ≤ (if n.sqrt^2 = n then n.sqrt else n.sqrt+1)^2
  split
  · rename_i h
    exact h.ge
  · exact (Nat.lt_succ_sqrt' n).le

theorem ceilSqrt_le_iff {n k : ℕ} : ceilSqrt n ≤ k ↔ n ≤ k^2 := by
  refine ⟨fun h => (le_ceilSqrt_sq n).trans (Nat.pow_le_pow_left h 2), ?_⟩
  intro h
  change (if n.sqrt^2 = n then n.sqrt else n.sqrt+1) ≤ k
  split
  · rename_i he
    by_contra! hlt
    have hs := Nat.pow_lt_pow_left hlt (show (2 : ℕ) ≠ 0 by decide)
    rw [he] at hs
    exact (not_lt_of_ge h) hs
  · rename_i he
    have hsmall := lt_of_le_of_ne (Nat.sqrt_le' n) he
    have hk : n.sqrt < k := by
      by_contra! hn
      exact (not_lt_of_ge (h.trans (Nat.pow_le_pow_left hn 2))) hsmall
    exact hk
-- The least integer not smaller than a nonnegative integer quotient.
def roundUpQuotient (p q : ℕ) : ℕ :=
  p / q + if p % q = 0 then 0 else 1

theorem le_mul_roundUpQuotient (p q : ℕ) (hq : 0 < q) :
    p ≤ q * roundUpQuotient p q := by
  have h := Nat.mod_add_div p q
  have hb := Nat.mod_lt p hq
  unfold roundUpQuotient
  split
  · rename_i hz
    rw [add_zero]
    omega
  · rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Absolute horizontal Fourier coefficient sum, in units of 10⁻³.
The negative axial shifts have the reflected vertical sign. -/
def axialVerticalCoefficientMilli (lag q : ℤ) : ℕ :=
  if lag = 0 then
    if q = 0 then 2250 else if q = 1 ∨ q = -1 then 25 else 0
  else
    if lag = 1 then
      if q = 0 then 300 else if q = 1 then 200 else 0
    else if lag = -1 then
      if q = 0 then 300 else if q = -1 then 200 else 0
    else if (lag = 2 ∧ q = 1) ∨ (lag = -2 ∧ q = -1) then 490 else 0

/-- One hundred times the squared modulus of n+1/2+0.7i. -/
def halfShiftModulusSq100 (n : ℤ) : ℕ :=
  25*(2*n+1).natAbs^2+49

theorem halfShiftModulusSq100_cast (n : ℤ) :
    (halfShiftModulusSq100 n : ℝ) / 100 = ((n : ℝ)+1/2)^2+49/100 := by
  simp only [halfShiftModulusSq100, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_natAbs, Int.cast_abs, sq_abs, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  ring

/-- Force entry in the millionths grid, obtained from one rounded integer
square root of the fully squared source expression. -/
def forceEntryMillion (n m q : ℤ) : ℕ :=
  ceilSqrt ((10*axialVerticalCoefficientMilli (n-m) q)^2 *
    halfShiftModulusSq100 n * halfShiftModulusSq100 m)

/-- The force grid entry bounds the actual unrounded value in the source
row estimate. -/
theorem forceEntryMillion_dominates (n m q : ℤ) :
    (axialVerticalCoefficientMilli (n-m) q : ℝ)/1000 *
      Real.sqrt ((((n : ℝ)+1/2)^2+49/100) * (((m : ℝ)+1/2)^2+49/100)) ≤
        (forceEntryMillion n m q : ℝ)/1000000 := by
  rw [← halfShiftModulusSq100_cast n, ← halfShiftModulusSq100_cast m]
  have hn : 0 ≤ (halfShiftModulusSq100 n : ℝ)/100 := by positivity
  have hm : 0 ≤ (halfShiftModulusSq100 m : ℝ)/100 := by positivity
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hn hm)]
  have h := le_ceilSqrt_sq ((10*axialVerticalCoefficientMilli (n-m) q)^2 *
    halfShiftModulusSq100 n * halfShiftModulusSq100 m)
  have hReal : (10*(axialVerticalCoefficientMilli (n-m) q : ℝ))^2 *
      (halfShiftModulusSq100 n : ℝ) * (halfShiftModulusSq100 m : ℝ) ≤
        (forceEntryMillion n m q : ℝ)^2 := by exact_mod_cast h
  nlinarith only [hReal]

/-- The diagonal signed weight in thousandths, by reflected axial pair. -/
def signedWeightMilli (n : ℤ) : ℕ :=
  match (if 0 ≤ n then n.toNat else (-1-n).toNat) with
  | 0 => 1000
  | 1 => 434
  | 2 => 1391
  | 3 => 250
  | _ => 350

/-- The source iteration seed in thousandths, by reflected axial pair. -/
def iterationSeedMilli (n : ℤ) : ℕ :=
  match (if 0 ≤ n then n.toNat else (-1-n).toNat) with
  | 0 => 1000
  | 1 => 816
  | 2 => 557
  | 3 => 898
  | _ => 586

/-- Magnitude of a second-harmonic center crossing in thousandths. -/
def centerCrossingMilli (n : ℤ) : ℕ :=
  if n = -1 ∨ n = 2 then 1470 else 868

/-- The vertical row with the fixed axial range −5 through 4. -/
abbrev DetuningRow := ℤ × ℤ

/-- The geometry used by the preliminary row certificate. -/
structure DetuningGrid where
  radius : ℕ
  strip : ℕ
  lowerMargin : ℕ

namespace DetuningGrid

def width (g : DetuningGrid) : ℕ := 2*g.radius+1

def size (g : DetuningGrid) : ℕ := 10*g.width

def row (g : DetuningGrid) (i : ℕ) : DetuningRow :=
  (((i/g.width : ℕ) : ℤ)-5, ((i%g.width : ℕ) : ℤ) - (g.radius : ℤ))

def index (g : DetuningGrid) (p : DetuningRow) : ℕ :=
  (p.1+5).toNat*g.width + (p.2+(g.radius : ℤ)).toNat

def contains (g : DetuningGrid) (p : DetuningRow) : Bool :=
  decide (-5 ≤ p.1 ∧ p.1 ≤ 4 ∧ p.2.natAbs ≤ g.radius)

def gap (g : DetuningGrid) (r : ℤ) : ℕ :=
  min (12+r.natAbs^2) (g.lowerMargin-r.natAbs^2)

end DetuningGrid

/-- One stored row entry per separately rounded placement. Retaining
duplicates makes the distinction between separate and combined rounding
explicit. -/
abbrev DetuningSparseRows := Array (List (ℕ × ℕ))

private def forceStencil (n : ℤ) : List (ℤ × ℤ × ℕ) := do
  let a ← List.range 10
  let v ← List.range 3
  let m := (a : ℤ)-5
  let q := (v : ℤ)-1
  let b := forceEntryMillion n m q
  if b = 0 then [] else [(m,q,b)]

private def forceStencils : Array (List (ℤ × ℤ × ℕ)) :=
  (List.range 10).toArray.map fun n : ℕ => forceStencil ((n : ℤ)-5)

private def forceRow (g : DetuningGrid) (p : DetuningRow) : List (DetuningRow × ℕ) :=
  (forceStencils.getD (p.1+5).toNat []).filterMap fun (m,q,b) =>
    let out := (m,p.2-q)
    if g.contains out then some (out,b) else none

private def placeSymmetric (g : DetuningGrid) (p q : DetuningRow) (v : ℕ)
    (R : DetuningSparseRows) : DetuningSparseRows :=
  if g.contains p && g.contains q then
    let i := g.index p
    let j := g.index q
    (R.modify i ((j,v) :: ·)).modify j ((i,v) :: ·)
  else R

/-- Round each low-strip product independently on the 10⁻⁸ grid. -/
def lowStripPlacement (g : DetuningGrid) (n r : ℤ) (x y : ℕ) : ℕ :=
  roundUpQuotient (centerCrossingMilli n*x*y) (10000000*g.gap r*g.gap (r-1))

/-- Round each exterior commutator placement independently on the 10⁻⁸ grid. -/
def exteriorPlacement (n r : ℤ) (x : ℕ) : ℕ :=
  roundUpQuotient (centerCrossingMilli n*x) (10*(2*r-1).natAbs)

/-- Principal restriction of the preliminary rounded matrix. At a high
edge a unit coordinate must be inside the box to contribute, so the
top endpoint may be one layer beyond the box. -/
def preliminarySparseRows (g : DetuningGrid) : DetuningSparseRows := Id.run do
  let mut R := Array.replicate g.size []
  for n₀ in List.range 4 do
    let n := (n₀ : ℤ)-1
    for r₀ in List.range (g.width+1) do
      let r := (r₀ : ℤ)-(g.radius : ℤ)
      let i : DetuningRow := (n,r)
      let j : DetuningRow := (n-2,r-1)
      let us := forceRow g i
      let vs := forceRow g j
      if r.natAbs ≤ g.strip && (r-1).natAbs ≤ g.strip then
        for (p,x) in us do
          for (q,y) in vs do
            R := placeSymmetric g p q (lowStripPlacement g n r x y) R
      else
        for (p,x) in us do
          R := placeSymmetric g p j (exteriorPlacement n r x) R
        for (q,y) in vs do
          R := placeSymmetric g q i (exteriorPlacement n r y) R
  return R

/-- The exact integer row response; the real value has two factors
of the 10⁻⁸ grid unit. -/
def rowResponse (R : DetuningSparseRows) (x : Array ℕ) (i : ℕ) : ℕ :=
  (R.getD i []).foldl (fun sum (j,v) => sum+v*x.getD j 0) 0

def gridInitial (g : DetuningGrid) : Array ℕ :=
  (List.range g.size).toArray.map fun i => 100000*iterationSeedMilli (g.row i).1

/-- One simultaneous update with the prescribed floor and frozen tail. -/
def gridUpdate (g : DetuningGrid) (R : DetuningSparseRows) (top : ℕ)
    (x : Array ℕ) : Array ℕ :=
  x.mapIdx fun i _ =>
    let p := g.row i
    let b := iterationSeedMilli p.1
    if p.2.natAbs ≤ top then
      3000*b + rowResponse R x i / (100000*signedWeightMilli p.1)
    else 100000*b

def preliminaryGrid : DetuningGrid := ⟨33,19,368⟩

def preliminaryRows : DetuningSparseRows := preliminarySparseRows preliminaryGrid

/-- The source's seventy simultaneous updates with all vertical layers
from 28 outward held at the seed. -/
def preliminaryVector : Array ℕ :=
  (List.range 70).foldl
    (fun x _ => gridUpdate preliminaryGrid preliminaryRows 27 x) (gridInitial preliminaryGrid)

/-- Check exactly the source lower bound on the vector and the strict
weighted row ratio on the stated interior layers. -/
def checkPreliminaryWitness (R : DetuningSparseRows) (x : Array ℕ) : Bool :=
  x.size == preliminaryGrid.size &&
    x.all (fun v => 1680514 ≤ v) &&
    (List.range preliminaryGrid.size).all (fun i =>
      let p := preliminaryGrid.row i
      if p.2.natAbs ≤ 31 then
        10*rowResponse R x i ≤ 997555*signedWeightMilli p.1*x.getD i 0
      else true)

end PeriodicAcoustic.Class62

