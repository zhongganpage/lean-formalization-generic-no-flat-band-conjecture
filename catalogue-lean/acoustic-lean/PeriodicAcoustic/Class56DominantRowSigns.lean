import PeriodicAcoustic.Class56SquareSigns
import PeriodicAcoustic.AxialProjection

/-! The dominant positive-side stencil contributes its exact
half-shift weights on the first four axial rows. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class56

open Class37 Class49

attribute [local instance] circleHaarMeasureSpace

/-- Any finite selection of axial rows can be retained in a positive
weighted physical Fourier sum. -/
theorem weighted_axialRows_le_of_positiveSupport (f : CellL2)
    (hf : AxialL2SupportedOn (Ioi (0:ℤ)) f) (w : ℤ → ℝ)
    (hw : ∀ r > 0, 0 ≤ w r) (J : Finset ℤ) {A : ℝ}
    (hA : HasSum (fun n : Index => w (n 0)*‖mFourierCoeff f n‖^2) A) :
    (∑ r ∈ J, w r*‖axialL2Projection r f‖^2) ≤ A := by
  let a (r : ℤ) (n : Index) := w r*‖mFourierCoeff (axialL2Projection r f) n‖^2
  have ha (r : ℤ) : HasSum (a r) (w r*‖axialL2Projection r f‖^2) := by
    have h : HasSum (fun n : Index => ‖mFourierCoeff (axialL2Projection r f) n‖^2)
        (‖axialL2Projection r f‖^2) := by
      rw [← mass_eq_norm,mass_fourierCoeff]
      exact hasSum_sq_mFourierCoeff _
    exact h.mul_left _
  have hx : HasSum (fun n => ∑ r ∈ J, a r n) (∑ r ∈ J, w r*‖axialL2Projection r f‖^2) := by
    exact hasSum_sum (fun r _ => ha r)
  rw [← hx.tsum_eq,← hA.tsum_eq]
  apply hx.summable.tsum_le_tsum _ hA.summable
  intro n
  have hTerm (r : ℤ) : a r n = if n 0 = r then w r*‖mFourierCoeff f n‖^2 else 0 := by
    by_cases hr : n 0 = r <;> simp [a,axialL2Projection_coeff,hr]
  simp_rw [hTerm]
  rw [Finset.sum_ite_eq]
  by_cases hp : n 0 ∈ J
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp]
    by_cases hn : n 0 ∈ Ioi (0:ℤ)
    · exact mul_nonneg (hw _ hn) (sq_nonneg _)
    · simp [hf n hn]

/-- Fourier multiplication commutes with row extraction after shifting
the row label by the integer axial displacement. -/
theorem axialL2Projection_character_shift (r : ℤ) (q : Index) (f : CellL2) :
    axialL2Projection r (characterL2Mul q f) =
      characterL2Mul q (axialL2Projection (r-q 0) f) := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,axialL2Projection_coeff,characterL2Mul_coeff]
  have h : (n-q) 0 = r-q 0 ↔ n 0 = r := by
    change n 0-q 0 = r-q 0 ↔ n 0 = r
    omega
  simp only [h]

theorem axialL2Projection_characterFactor (r : ℤ) (q : Index) (c : ℂ) (f : CellL2) :
    axialL2Projection r (characterFactorValue q c f) = axialL2Projection r f+
      c • characterL2Mul q (axialL2Projection (r-q 0) f) := by
  simp only [characterFactorValue,add_apply,one_apply_eq_self,smul_apply,map_add,map_smul,
    axialL2Projection_character_shift]

private theorem axialL2Projection_eq_zero_nonpos (f : CellL2) (r : ℤ) (hr : r ≤ 0)
    (hf : AxialL2SupportedOn (Ioi (0:ℤ)) f) : axialL2Projection r f = 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,axialL2Projection_coeff,map_zero]
  by_cases hn : n 0 = r
  · have hn' : n 0 ∉ Ioi (0:ℤ) := by
      change ¬ (0:ℤ) < n 0
      omega
    simp [hn,hf n hn']
  · simp [hn]

/-- The dominant factor leaves the first two positive outer rows unchanged. -/
theorem dominantFactor_axialProjection_eq_of_firstTwo (r : ℤ) (hr : r ≤ 2)
    (f : CellL2) (hf : AxialL2SupportedOn (Ioi (0:ℤ)) f) :
    axialL2Projection r (characterFactorValue (g 2 0 1) 1 f) = axialL2Projection r f := by
  rw [axialL2Projection_characterFactor]
  have hz := axialL2Projection_eq_zero_nonpos f (r-(g 2 0 1) 0) (by
    change r-2 ≤ 0
    omega) hf
  rw [hz,map_zero,smul_zero,add_zero]

/-- The first four positive axial rows retain their exact weights in
the normalized dominant square pairing. -/
theorem dominantFactor_firstFourRowBound (u : formGraph 0)
    (hu : AxialL2SupportedOn (Ioi (0:ℤ)) (formGraphValue 0 u)) :
    (∑ r ∈ Finset.Icc (1:ℤ) 4, ((r:ℝ)-1/2)*
      ‖axialL2Projection r (characterFactorValue (g 2 0 1) 1 (formGraphValue 0 u))‖^2) ≤
      (inner ℂ (characterFactorValue (g 2 0 1) 1 (formGraphValue 0 u))
        (characterFactorValue (g 2 0 1) 1 (halfShiftGraphMomentum u))).re := by
  let f := characterFactorValue (g 2 0 1) 1 (formGraphValue 0 u)
  have hpos : AxialL2SupportedOn (Ioi (0:ℤ)) f :=
    characterFactor_positiveSupport (g 2 0 1) 1 (by decide +kernel) _ hu
  have h := characterFactor_normalized_momentum_hasSum (g 2 0 1) 1 (by norm_num) u
  have h' : HasSum (fun n : Index => ((n 0 : ℝ)-1/2)*‖mFourierCoeff f n‖^2)
      (inner ℂ f (characterFactorValue (g 2 0 1) 1 (halfShiftGraphMomentum u))).re := by
    apply h.congr_fun
    intro n
    change ((n 0 : ℝ)-1/2)*‖mFourierCoeff f n‖^2 =
      ((n 0 : ℝ)+1/2-(2:ℝ)/2)*‖mFourierCoeff f n‖^2
    ring
  exact weighted_axialRows_le_of_positiveSupport f hpos (fun r => (r:ℝ)-1/2) (fun r hr => by
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    linarith only [hr']) _ h'

end PeriodicAcoustic.Class56
