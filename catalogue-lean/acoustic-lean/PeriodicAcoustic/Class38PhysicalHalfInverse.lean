import PeriodicAcoustic.Class38HalfWeakInverse
import PeriodicAcoustic.SharpComplexExterior
import PeriodicAcoustic.Class37PhysicalOuterSign

/-! Physical half-fibre resolvents at linked complex phase. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class43 Class37

attribute [local instance] circleHaarMeasureSpace

/-- Uniform ellipticity gives a real Gårding estimate on the fixed
physical graph at each complex phase and real energy. -/
theorem physicalGarding (A : Field) (hA : BoundedField A)
    (hc : ∀ i j, Continuous fun x => A x i j) (hs : ∀ x i j, A x i j = A x j i)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (z : Fin 3 → ℂ) :
    ∃ c > 0, ∃ D ≥ 0, ∀ u : formGraph 0,
      c*‖u‖^2 ≤ (inner ℂ u (complexFormPencil A hA E z u)).re+D*‖formGraphValue 0 u‖^2 := by
  let k : Phase := fun i => (z i).re
  let b : Phase := fun i => (z i).im
  have hz : phaseWithImaginaryPart k b = z := by
    funext i
    simpa only [phaseWithImaginaryPart,k,b,mul_comm Complex.I] using Complex.re_add_im (z i)
  have hBcont : Continuous (imaginaryPhaseQuadratic A b) := by
    unfold imaginaryPhaseQuadratic
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (hc i j)
  obtain ⟨B,hB⟩ := (isCompact_range hBcont).bddAbove
  let C := 1+‖(formGraphShift k 0).toContinuousLinearMap‖
  have hC : 0 < C := by dsimp only [C]; positivity
  let c := min a 1/C^2
  let D := max (B+E+1) 0
  refine ⟨c,by dsimp only [c]; positivity,D,le_max_right _ _,fun u => ?_⟩
  let v := formGraphEquiv k (formGraphShift 0 k u)
  let f := formGraphValue 0 u
  have hval : v.val = f := formGraphValue_shift 0 k u
  have hn := formGraph_kinetic_norm k (formGraphShift 0 k u)
  rw [formGraphValue_shift] at hn
  have hgrad := (gradient_parseval k v.val v.grad v.grad_coeff).summable
  rw [hval] at hgrad
  have hmass := (hasSum_sq_mFourierCoeff f).summable
  have hsum : (∑' n, (a*modeWeight k n-B-E)*‖mFourierCoeff f n‖^2) =
      a*kinetic k (mFourierCoeff f)-(B+E)*‖f‖^2 := by
    rw [← mass_eq_norm,mass,kinetic]
    simp_rw [sub_sub,sub_mul,mul_assoc]
    rw [Summable.tsum_sub (hgrad.mul_left a) (hmass.mul_left (B+E)),tsum_mul_left,tsum_mul_left]
  have hlower := complexFormPencil_realPart_ge_fourierWeight A hA hs hell k b
    (fun x => hB (mem_range_self x)) (E := E) le_rfl u
  rw [hz] at hlower
  change (∑' n, (a*modeWeight k n-B-E)*‖mFourierCoeff f n‖^2) ≤ _ at hlower
  rw [hsum] at hlower
  have hD : a*kinetic k (mFourierCoeff f)+‖f‖^2 ≤
      (inner ℂ u (complexFormPencil A hA E z u)).re+D*‖f‖^2 := by
    have hD₀ := mul_le_mul_of_nonneg_right (le_max_left (B+E+1) (0 : ℝ)) (sq_nonneg ‖f‖)
    dsimp only [D]
    linarith only [hlower,hD₀]
  have hKin : 0 ≤ kinetic k (mFourierCoeff f) :=
    tsum_nonneg fun n => mul_nonneg (modeWeight_nonneg k n) (sq_nonneg _)
  have hShift : ‖u‖ ≤ C*‖formGraphShift 0 k u‖ := by
    calc
      ‖u‖ = ‖formGraphShift k 0 (formGraphShift 0 k u)‖ :=
        congrArg norm ((formGraphShift 0 k).symm_apply_apply u).symm
      _ ≤ ‖(formGraphShift k 0).toContinuousLinearMap‖*‖formGraphShift 0 k u‖ :=
        (formGraphShift k 0).toContinuousLinearMap.le_opNorm _
      _ ≤ C*‖formGraphShift 0 k u‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  have hShiftSq : ‖u‖^2/C^2 ≤ ‖formGraphShift 0 k u‖^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
    calc
      _ ≤ (C*‖formGraphShift 0 k u‖)^2 := pow_le_pow_left₀ (norm_nonneg u) hShift 2
      _ = _ := by ring
  calc
    _ = min a 1*(‖u‖^2/C^2) := by dsimp only [c]; ring
    _ ≤ min a 1*‖formGraphShift 0 k u‖^2 :=
      mul_le_mul_of_nonneg_left hShiftSq (le_min ha.le zero_le_one)
    _ ≤ a*kinetic k (mFourierCoeff f)+‖f‖^2 := by
      rw [hn,mul_add]
      have h₁ := mul_le_mul_of_nonneg_right (min_le_left a 1) hKin
      have h₂ := mul_le_mul_of_nonneg_right (min_le_right a 1) (sq_nonneg ‖f‖)
      linarith only [h₁,h₂]
    _ ≤ _ := hD

/-- The physical half-fibre inverse at an arbitrary complex phase of a
continuous elliptic symmetric field. -/
theorem exists_axialHalfWeakInverse_complexFormPencil_signedOrientation
    (A : Field) (hA : BoundedField A)
    (hc : ∀ i j, Continuous fun x => A x i j) (hs : ∀ x i j, A x i j = A x j i)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (z : Fin 3 → ℂ)
    (σ : ℤ) (s : ℝ) (hOrientation : |s| = 1) {γ : ℝ} (hγ : 0 < γ)
    (hIm : ∀ u : axialHalfGraph σ,
      γ*‖axialHalfValue σ u‖^2 ≤ s*(inner ℂ u.1 (complexFormPencil A hA E z u.1)).im) :
    ∃ S : CellL2 →L[ℂ] axialHalfGraph σ,
      (∀ (f : CellL2) (v : axialHalfGraph σ),
        inner ℂ v.1 (complexFormPencil A hA E z (S f).1) = inner ℂ (axialHalfValue σ v) f) ∧
      ‖(axialHalfValue σ).comp S‖ ≤ γ⁻¹ ∧
      ∀ (f : CellL2) (u : axialHalfGraph σ),
        (∀ v : axialHalfGraph σ, inner ℂ v.1 (complexFormPencil A hA E z u.1) = inner ℂ (axialHalfValue σ v) f) →
        u = S f := by
  obtain ⟨c,hc',D,hD,hGard⟩ := physicalGarding A hA hc hs ha hell E z
  exact exists_axialHalfWeakInverse_signedOrientation σ s hOrientation
    (complexFormPencil A hA E z) hc' hD hγ
    (fun u => hGard u.1) hIm

theorem exists_axialHalfWeakInverse_complexFormPencil (A : Field) (hA : BoundedField A)
    (hc : ∀ i j, Continuous fun x => A x i j) (hs : ∀ x i j, A x i j = A x j i)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (z : Fin 3 → ℂ)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) {γ : ℝ} (hγ : 0 < γ)
    (hIm : ∀ u : axialHalfGraph σ,
      γ*‖axialHalfValue σ u‖^2 ≤ (σ : ℝ)*(inner ℂ u.1 (complexFormPencil A hA E z u.1)).im) :
    ∃ S : CellL2 →L[ℂ] axialHalfGraph σ,
      (∀ (f : CellL2) (v : axialHalfGraph σ),
        inner ℂ v.1 (complexFormPencil A hA E z (S f).1) = inner ℂ (axialHalfValue σ v) f) ∧
      ‖(axialHalfValue σ).comp S‖ ≤ γ⁻¹ ∧
      ∀ (f : CellL2) (u : axialHalfGraph σ),
        (∀ v : axialHalfGraph σ, inner ℂ v.1 (complexFormPencil A hA E z u.1) = inner ℂ (axialHalfValue σ v) f) →
        u = S f :=
  exists_axialHalfWeakInverse_complexFormPencil_signedOrientation A hA hc hs ha hell E z σ (σ:ℝ)
    (by rcases hσ with h | h <;> simp [h]) hγ hIm

theorem axialHalfValue_support_positive (u : axialHalfGraph 1) :
    AxialL2SupportedOn (Ioi (0 : ℤ)) (axialHalfValue 1 u) := by
  have hu := (axialHalfGraph_mem_iff 1 u.1).mp u.property
  intro n hn
  change mFourierCoeff (formGraphValue 0 u.1) n = 0
  rw [← hu,axialSectorGraphProjection_value_coeff]
  simp only [axialSectorLabel_eq_pos_iff,ite_eq_right (show ¬0 < n 0 from hn)]

theorem axialHalfValue_support_negative (u : axialHalfGraph (-1)) :
    AxialL2SupportedOn (Iio (0 : ℤ)) (axialHalfValue (-1) u) := by
  have hu := (axialHalfGraph_mem_iff (-1) u.1).mp u.property
  intro n hn
  change mFourierCoeff (formGraphValue 0 u.1) n = 0
  rw [← hu,axialSectorGraphProjection_value_coeff]
  simp only [axialSectorLabel_eq_neg_iff,ite_eq_right (show ¬n 0 < 0 from hn)]

end PeriodicAcoustic.Class38
