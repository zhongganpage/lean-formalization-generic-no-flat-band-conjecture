import PeriodicAcoustic.Class53MatrixFourierPower
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Actual matrix Fourier coefficients of a finite polynomial power have
a cubic-support and geometric-amplitude Wiener envelope. -/

noncomputable section

open UnitAddTorus MeasureTheory Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Haar Fourier coefficient with values in the matrix L² operator norm. -/
def matrixFourierCoefficient (F : Cell → MaterialMatrix) (r : Index) : MaterialMatrix :=
  ∫ x : Cell, mFourier (-r) x • F x

theorem matrixStencilValue_continuous (L : MatrixStencil) :
    Continuous (matrixStencilValue L) := by
  induction L with
  | nil =>
    rw [show matrixStencilValue [] = fun _ : Cell => (0 : MaterialMatrix) from
      funext matrixStencilValue_nil]
    exact continuous_const
  | cons p L ih =>
    rw [show matrixStencilValue (p::L) =
      fun x : Cell => mFourier p.1 x • p.2+matrixStencilValue L x from
      funext (matrixStencilValue_cons p L)]
    have hp : Continuous (fun x : Cell => mFourier p.1 x • p.2) :=
      (mFourier p.1).continuous.smul
        (continuous_const : Continuous (fun _ : Cell => p.2))
    exact hp.add ih

private theorem integral_matrixCharacter (g : Index) :
    (∫ x : Cell, mFourier g x) = if g = 0 then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 3)) (0 : Index) g
  simpa [ContinuousMap.inner_toLp, mFourierLp, mFourier_zero, eq_comm] using h

private theorem character_norm_one (g : Index) (x : Cell) : ‖mFourier g x‖ = 1 := by
  simp [mFourier, Fin.prod_univ_three, fourier_apply, Circle.norm_coe]

theorem matrixFourierCoefficient_add {F G : Cell → MaterialMatrix}
    (hF : Continuous F) (hG : Continuous G) (r : Index) :
    matrixFourierCoefficient (fun x => F x+G x) r =
      matrixFourierCoefficient F r+matrixFourierCoefficient G r := by
  simp only [matrixFourierCoefficient, smul_add]
  have hFI : Integrable (fun x : Cell => mFourier (-r) x • F x) :=
    ((mFourier (-r)).continuous.smul hF).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hGI : Integrable (fun x : Cell => mFourier (-r) x • G x) :=
    ((mFourier (-r)).continuous.smul hG).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integral_add hFI hGI

private theorem matrixFourierCoefficient_character (A : MaterialMatrix) (g r : Index) :
    matrixFourierCoefficient (fun x => mFourier g x • A) r = if g = r then A else 0 := by
  unfold matrixFourierCoefficient
  simp_rw [smul_smul, ← mFourier_add, show -r+g = g-r by abel]
  rw [integral_smul_const, integral_matrixCharacter]
  simp [sub_eq_zero, ite_smul]

/-- A matrix stencil's Fourier coefficient is the sum of its terms at
that frequency, accounting for any repeated offsets. -/
theorem matrixFourierCoefficient_stencil (L : MatrixStencil) (r : Index) :
    matrixFourierCoefficient (matrixStencilValue L) r =
      ((L.filter fun p => decide (p.1 = r)).map Prod.snd).sum := by
  induction L with
  | nil => simp [matrixFourierCoefficient, matrixStencilValue_nil]
  | cons p L ih =>
    have h : matrixStencilValue (p::L) =
        fun x => mFourier p.1 x • p.2+matrixStencilValue L x :=
      funext (matrixStencilValue_cons p L)
    have hp : Continuous (fun x : Cell => mFourier p.1 x • p.2) :=
      (mFourier p.1).continuous.smul
        (continuous_const : Continuous (fun _ : Cell => p.2))
    rw [h, matrixFourierCoefficient_add hp
      (matrixStencilValue_continuous L), matrixFourierCoefficient_character, ih]
    by_cases hEq : p.1 = r <;> simp [hEq]

theorem matrixFourierCoefficient_stencil_zero (L : MatrixStencil) (r : Index)
    (h : r ∉ L.map Prod.fst) : matrixFourierCoefficient (matrixStencilValue L) r = 0 := by
  rw [matrixFourierCoefficient_stencil]
  have hz : (L.filter fun p => decide (p.1 = r)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    have hP := List.mem_filter.mp hp
    exact h (List.mem_map.mpr ⟨p,hP.1,of_decide_eq_true hP.2⟩)
  rw [hz, List.map_nil, List.sum_nil]

/-- A uniform physical operator-norm bound controls each matrix Fourier
coefficient with constant one. -/
theorem matrixFourierCoefficient_norm_le (F : Cell → MaterialMatrix) (r : Index) (C : ℝ)
    (hF : ∀ x, ‖F x‖ ≤ C) : ‖matrixFourierCoefficient F r‖ ≤ C := by
  unfold matrixFourierCoefficient
  have h : ∀ x : Cell, ‖mFourier (-r) x • F x‖ ≤ C := by
    intro x
    simpa only [norm_smul, character_norm_one, one_mul] using hF x
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := (volume : Measure Cell))
      (Filter.Eventually.of_forall h)

/-- The Wiener mass of a stencil power grows at most by its cubic number
of frequencies and decays geometrically under a uniform spectral bound. -/
theorem matrixStencilPower_Wiener_norm_le (L : MatrixStencil) (N k : ℕ) (hk : 0 < k)
    (hL : ∀ p ∈ L, p.1 ∈ modeCube N) (q : ℝ)
    (hq : ∀ x, ‖matrixStencilValue L x‖ ≤ q) :
    (∑' r : Index, ‖matrixFourierCoefficient (matrixStencilValue (matrixStencilPower L k)) r‖) ≤
      ((2*(k*N)+1 : ℕ) : ℝ)^3*q^k := by
  let M := matrixStencilPower L k
  have hOutside (r : Index) (hr : r ∉ modeCube (k*N)) :
      matrixFourierCoefficient (matrixStencilValue M) r = 0 := by
    apply matrixFourierCoefficient_stencil_zero
    intro hn
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hn
    exact hr (matrixStencilPower_mem_modeCube L N k hL p hp)
  rw [tsum_eq_sum (s := modeCube (k*N)) (fun r hr => by rw [hOutside r hr, norm_zero])]
  calc
    _ ≤ ∑ r ∈ modeCube (k*N), q^k := by
      apply Finset.sum_le_sum
      intro r _
      apply matrixFourierCoefficient_norm_le
      intro x
      rw [matrixStencilPower_value]
      exact (norm_pow_le' _ hk).trans (pow_le_pow_left₀ (norm_nonneg _) (hq x) k)
    _ = _ := by simp [modeCube_card, nsmul_eq_mul]

end PeriodicAcoustic.Class53
