import PeriodicAcoustic.Class53MatrixStencil
import PeriodicAcoustic.LowModeMass
import Mathlib.Data.Fintype.BigOperators

/-! Pointwise products of finite matrix Fourier polynomials, with a
polynomial bound on the number of distinct power frequencies. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

theorem matrixStencilValue_nil (x : Cell) : matrixStencilValue [] x = 0 := by
  ext i j
  rfl

theorem matrixStencilValue_cons (p : Index × MaterialMatrix) (L : MatrixStencil) (x : Cell) :
    matrixStencilValue (p::L) x = mFourier p.1 x • p.2+matrixStencilValue L x := by
  ext i j
  change p.2 i j*mFourier p.1 x+(matrixStencilValue L x) i j =
    mFourier p.1 x*p.2 i j+(matrixStencilValue L x) i j
  rw [mul_comm (p.2 i j)]

theorem matrixStencilValue_append (L M : MatrixStencil) (x : Cell) :
    matrixStencilValue (L++M) x = matrixStencilValue L x+matrixStencilValue M x := by
  induction L with
  | nil => simp [matrixStencilValue_nil]
  | cons p L ih =>
    rw [List.cons_append, matrixStencilValue_cons, matrixStencilValue_cons, ih, add_assoc]

/-- Ordered multiplication of two finite matrix Fourier stencils. -/
def matrixStencilProduct (L M : MatrixStencil) : MatrixStencil :=
  L.flatMap fun p => M.map fun q => (p.1+q.1,p.2*q.2)

private theorem matrixStencilValue_leftMultiply (p : Index × MaterialMatrix)
    (L : MatrixStencil) (x : Cell) :
    matrixStencilValue (L.map fun q => (p.1+q.1,p.2*q.2)) x =
      (mFourier p.1 x • p.2)*matrixStencilValue L x := by
  induction L with
  | nil => simp [matrixStencilValue_nil]
  | cons q L ih =>
    have h : (mFourier p.1 x • p.2)*(mFourier q.1 x • q.2) =
        mFourier (p.1+q.1) x • (p.2*q.2) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mFourier_add]
    rw [List.map_cons, matrixStencilValue_cons, matrixStencilValue_cons, ih,
      mul_add, h]

/-- The finite product evaluates to actual pointwise matrix multiplication,
with the order of factors preserved. -/
theorem matrixStencilProduct_value (L M : MatrixStencil) (x : Cell) :
    matrixStencilValue (matrixStencilProduct L M) x =
      matrixStencilValue L x*matrixStencilValue M x := by
  induction L with
  | nil => simp [matrixStencilProduct, matrixStencilValue_nil]
  | cons p L ih =>
    change matrixStencilValue ((M.map fun q => (p.1+q.1,p.2*q.2))++matrixStencilProduct L M) x = _
    rw [matrixStencilValue_append, matrixStencilValue_leftMultiply, ih, matrixStencilValue_cons, add_mul]

/-- The finite stencil for a nonnegative integer power. -/
def matrixStencilPower (L : MatrixStencil) : ℕ → MatrixStencil
  | 0 => [(0,1)]
  | k+1 => matrixStencilProduct L (matrixStencilPower L k)

theorem matrixStencilPower_value (L : MatrixStencil) (k : ℕ) (x : Cell) :
    matrixStencilValue (matrixStencilPower L k) x = matrixStencilValue L x^k := by
  induction k with
  | zero =>
    rw [matrixStencilPower, matrixStencilValue_cons, matrixStencilValue_nil, pow_zero]
    simp [mFourier_zero]
  | succ k ih =>
    rw [matrixStencilPower, matrixStencilProduct_value, ih, pow_succ']

private theorem add_mem_modeCube {P Q : ℕ} {a b : Index}
    (ha : a ∈ modeCube P) (hb : b ∈ modeCube Q) : a+b ∈ modeCube (P+Q) := by
  simp only [modeCube, Fintype.mem_piFinset, Finset.mem_Icc] at ha hb ⊢
  intro i
  have hA := ha i
  have hB := hb i
  change -((P+Q : ℕ) : ℤ) ≤ a i+b i ∧ a i+b i ≤ ((P+Q : ℕ) : ℤ)
  push_cast
  omega

/-- The power stencil is supported in the box of radius kN whenever the
input stencil lies in the box of radius N. -/
theorem matrixStencilPower_mem_modeCube (L : MatrixStencil) (N k : ℕ)
    (hL : ∀ p ∈ L, p.1 ∈ modeCube N) :
    ∀ q ∈ matrixStencilPower L k, q.1 ∈ modeCube (k*N) := by
  induction k with
  | zero =>
    intro q hq
    simp only [matrixStencilPower, List.mem_singleton] at hq
    subst q
    simp [modeCube, Pi.zero_def]
  | succ k ih =>
    intro q hq
    unfold matrixStencilPower matrixStencilProduct at hq
    obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
    rw [Nat.succ_mul, add_comm (k*N) N]
    exact add_mem_modeCube (hL p hp) (ih s hs)

/-- The mode cube has exactly (2N+1)³ Fourier labels. -/
theorem modeCube_card (N : ℕ) : (modeCube N).card = (2*N+1)^3 := by
  rw [modeCube, Fintype.card_piFinset]
  have h : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2*N+1 := by
    rw [Int.card_Icc]
    omega
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Even if the product stencil has repeated offsets, its set of distinct
frequencies grows at most cubically with the exponent. -/
theorem matrixStencilPower_distinct_frequencies_card_le (L : MatrixStencil) (N k : ℕ)
    (hL : ∀ p ∈ L, p.1 ∈ modeCube N) :
    ((matrixStencilPower L k).map Prod.fst).toFinset.card ≤ (2*(k*N)+1)^3 := by
  rw [← modeCube_card (k*N)]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  exact matrixStencilPower_mem_modeCube L N k hL p hp

end PeriodicAcoustic.Class53
