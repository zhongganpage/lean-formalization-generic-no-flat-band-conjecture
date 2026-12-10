import PeriodicAcoustic.AxialProjection
import PeriodicAcoustic.Class49LowWindow

/-! The exact even and odd axial Fourier projections preserve the weak form
graph at every phase and commute with any row-preserving transverse map. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class50

open Class49

attribute [local instance] circleHaarMeasureSpace

private theorem l2_ext {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) :
    f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private def axialParityMask (p : ℤ) (f : CellL2) (n : Index) :=
  if n 0 % 2 = p then mFourierCoeff f n else 0

private theorem mask_le (p : ℤ) (f : CellL2) (n : Index) :
    ‖axialParityMask p f n‖^2 ≤ ‖mFourierCoeff f n‖^2 := by
  by_cases h : n 0 % 2 = p <;> simp [axialParityMask,h]

private theorem mask_summable (p : ℤ) (f : CellL2) :
    Summable (fun n => ‖axialParityMask p f n‖^2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (mask_le p f)
    (hasSum_sq_mFourierCoeff f).summable

private def parityLinear (p : ℤ) : CellL2 →ₗ[ℂ] CellL2 where
  toFun f := synthesizeL2 (axialParityMask p f) (mask_summable p f)
  map_add' f g := by
    apply l2_ext
    intro n
    rw [fourierCoeff_synthesizeL2,← coefficientCLM_apply n (_+_),map_add]
    simp only [coefficientCLM_apply,fourierCoeff_synthesizeL2]
    by_cases h : n 0 % 2 = p
    · simpa only [axialParityMask,h,ite_true,coefficientCLM_apply] using (coefficientCLM n).map_add f g
    · simp [axialParityMask,h]
  map_smul' c f := by
    apply l2_ext
    intro n
    rw [fourierCoeff_synthesizeL2,← coefficientCLM_apply n (_•_),map_smul]
    simp only [coefficientCLM_apply,fourierCoeff_synthesizeL2]
    by_cases h : n 0 % 2 = p <;> simp [axialParityMask,h,← coefficientCLM_apply]

private theorem parityLinear_coeff (p : ℤ) (f : CellL2) (n : Index) :
    mFourierCoeff (parityLinear p f) n = axialParityMask p f n :=
  fourierCoeff_synthesizeL2 _ (mask_summable p f) n

private theorem parityLinear_norm (p : ℤ) (f : CellL2) : ‖parityLinear p f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← mass_eq_norm,← mass_eq_norm f,mass,mass]
  simp only [parityLinear_coeff]
  exact (mask_summable p f).tsum_le_tsum (mask_le p f) (hasSum_sq_mFourierCoeff f).summable

/-- Retain precisely the axial labels with remainder p modulo two. -/
def axialParityL2 (p : ℤ) : CellL2 →L[ℂ] CellL2 :=
  (parityLinear p).mkContinuous 1 (fun f => by simpa only [one_mul] using parityLinear_norm p f)

theorem axialParityL2_coeff (p : ℤ) (f : CellL2) (n : Index) :
    mFourierCoeff (axialParityL2 p f) n =
      if n 0 % 2 = p then mFourierCoeff f n else 0 :=
  parityLinear_coeff p f n

theorem axialParityL2_axialL2Projection (p r : ℤ) (f : CellL2) :
    axialL2Projection r (axialParityL2 p f) =
      if r % 2 = p then axialL2Projection r f else 0 := by
  apply l2_ext
  intro n
  rw [axialL2Projection_coeff,axialParityL2_coeff]
  by_cases hr : r % 2 = p
  · rw [ite_eq_left hr,axialL2Projection_coeff]
    by_cases h : n 0 = r
    · simp [h,hr]
    · simp [h]
  · rw [ite_eq_right hr,← coefficientCLM_apply n (0 : CellL2),map_zero]
    by_cases h : n 0 = r
    · simp [h,hr]
    · simp [h]

/-- Every bounded map preserving each axial Fourier slice commutes with
either parity projection. -/
theorem axialParityL2_commutes_of_axial (p : ℤ) (T : CellL2 →L[ℂ] CellL2)
    (hT : ∀ r v, axialL2Projection r (T v) = T (axialL2Projection r v)) (f : CellL2) :
    T (axialParityL2 p f) = axialParityL2 p (T f) := by
  apply l2_ext
  intro n
  have h := hT (n 0) (axialParityL2 p f)
  rw [axialParityL2_axialL2Projection] at h
  rw [axialParityL2_coeff]
  by_cases hn : n 0 % 2 = p
  · rw [ite_eq_left hn,← hT] at h
    simpa only [coefficientCLM_apply,axialL2Projection_coeff,ite_true,ite_eq_left hn] using
      congrArg (coefficientCLM n) h
  · rw [ite_eq_right hn,map_zero] at h
    simpa only [coefficientCLM_apply,axialL2Projection_coeff,ite_true,ite_eq_right hn,←
      coefficientCLM_apply n (0 : CellL2),map_zero] using congrArg (coefficientCLM n) h

theorem axialParityL2_even_add_odd (f : CellL2) :
    axialParityL2 0 f+axialParityL2 1 f = f := by
  apply l2_ext
  intro n
  rw [← coefficientCLM_apply,map_add]
  simp only [coefficientCLM_apply,axialParityL2_coeff]
  rcases (show n 0 % 2 = 0 ∨ n 0 % 2 = 1 by omega) with h|h <;> simp [h]

theorem axialParityL2_even_odd_inner_zero (f g : CellL2) :
    inner ℂ (axialParityL2 0 f) (axialParityL2 1 g) = 0 := by
  have hs : HasSum (fun n => conj (mFourierCoeff (axialParityL2 0 f) n) *
      mFourierCoeff (axialParityL2 1 g) n) (inner ℂ (axialParityL2 0 f) (axialParityL2 1 g)) := by
    simpa only [L2.inner_def,RCLike.inner_apply'] using
      hasSum_prod_mFourierCoeff (axialParityL2 0 f) (axialParityL2 1 g)
  have hz : HasSum (fun _ : Index => (0 : ℂ)) (inner ℂ (axialParityL2 0 f) (axialParityL2 1 g)) := by
    apply hs.congr_fun
    intro n
    rcases (show n 0 % 2 = 0 ∨ n 0 % 2 = 1 by omega) with h|h <;>
      simp [axialParityL2_coeff,h]
  exact hz.unique hasSum_zero

theorem axialParityL2_norm_sq (f : CellL2) :
    ‖f‖^2 = ‖axialParityL2 0 f‖^2+‖axialParityL2 1 f‖^2 := by
  conv_lhs => rw [← axialParityL2_even_add_odd f]
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (axialParityL2 0 f) (axialParityL2 1 f) (axialParityL2_even_odd_inner_zero f f)

private def parityAmbient (p : ℤ) (k : Phase) : formGraph k →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun t : Option (Fin 3) =>
      (axialParityL2 p).comp ((PiLp.proj 2 _ t).comp (formGraph k).subtypeL)))

private theorem parityAmbient_apply (p : ℤ) (k : Phase) (u : formGraph k) (t : Option (Fin 3)) :
    parityAmbient p k u t = axialParityL2 p (u.1 t) := rfl

/-- Fourier parity projection on the graph of the shifted derivatives. -/
def axialParityGraph (p : ℤ) (k : Phase) : formGraph k →L[ℂ] formGraph k :=
  (parityAmbient p k).codRestrict (formGraph k) (fun u => (mem_formGraph k _).mpr (by
    intro j n
    simp only [parityAmbient_apply,axialParityL2_coeff]
    by_cases h : n 0 % 2 = p <;> simp [h,(mem_formGraph k _).mp u.property j n]))

abbrev axialParityEven (k : Phase) := axialParityGraph 0 k
abbrev axialParityOdd (k : Phase) := axialParityGraph 1 k

theorem axialParityGraph_value (p : ℤ) (k : Phase) (u : formGraph k) :
    formGraphValue k (axialParityGraph p k u) = axialParityL2 p (formGraphValue k u) :=
  parityAmbient_apply p k u none

theorem axialParityGraph_grad (p : ℤ) (k : Phase) (u : formGraph k) (j : Fin 3) :
    formGraphGrad k j (axialParityGraph p k u) = axialParityL2 p (formGraphGrad k j u) :=
  parityAmbient_apply p k u (some j)

theorem axialParityGraph_value_coeff (p : ℤ) (k : Phase) (u : formGraph k) (n : Index) :
    mFourierCoeff (formGraphValue k (axialParityGraph p k u)) n =
      if n 0 % 2 = p then mFourierCoeff (formGraphValue k u) n else 0 := by
  rw [axialParityGraph_value,axialParityL2_coeff]

theorem axialParityGraph_grad_coeff (p : ℤ) (k : Phase) (u : formGraph k) (j : Fin 3) (n : Index) :
    mFourierCoeff (formGraphGrad k j (axialParityGraph p k u)) n =
      if n 0 % 2 = p then mFourierCoeff (formGraphGrad k j u) n else 0 := by
  rw [axialParityGraph_grad,axialParityL2_coeff]

theorem axialParityGraph_even_add_odd (k : Phase) (u : formGraph k) :
    axialParityEven k u+axialParityOdd k u = u := by
  apply Subtype.ext
  ext1 t
  exact axialParityL2_even_add_odd (u.1 t)

theorem axialParityGraph_zeroAxialMean (p : ℤ) (k : Phase) (u : formGraph k)
    (hu : ZeroAxialMean (formGraphValue k u)) :
    ZeroAxialMean (formGraphValue k (axialParityGraph p k u)) := by
  intro n hn
  rw [axialParityGraph_value_coeff,hu n hn]
  split <;> rfl

theorem axialParityGraph_value_norm_sq (k : Phase) (u : formGraph k) :
    ‖formGraphValue k u‖^2 =
      ‖formGraphValue k (axialParityEven k u)‖^2+‖formGraphValue k (axialParityOdd k u)‖^2 := by
  change _ = ‖formGraphValue k (axialParityGraph 0 k u)‖^2+
    ‖formGraphValue k (axialParityGraph 1 k u)‖^2
  rw [axialParityGraph_value,axialParityGraph_value,← axialParityL2_norm_sq]

theorem axialParityGraph_grad_norm_sq (k : Phase) (u : formGraph k) (j : Fin 3) :
    ‖formGraphGrad k j u‖^2 =
      ‖formGraphGrad k j (axialParityEven k u)‖^2+‖formGraphGrad k j (axialParityOdd k u)‖^2 := by
  change _ = ‖formGraphGrad k j (axialParityGraph 0 k u)‖^2+
    ‖formGraphGrad k j (axialParityGraph 1 k u)‖^2
  rw [axialParityGraph_grad,axialParityGraph_grad,← axialParityL2_norm_sq]

end PeriodicAcoustic.Class50
