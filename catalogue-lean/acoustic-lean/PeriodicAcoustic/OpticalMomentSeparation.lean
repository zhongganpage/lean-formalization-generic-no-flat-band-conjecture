import PeriodicAcoustic.OpticalMomentVariance
import Mathlib.Analysis.Real.Sqrt

/-! Two negative probe levels separate both optical moment targets for any bounded nonconstant layer. -/

noncomputable section

open MeasureTheory

namespace PeriodicAcoustic.Remark098

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def opticalProbeRoot (A : X → ℝ) (t : ℝ) (x : X) := Real.sqrt (A x+t^2)

def axialMomentProduct (A : X → ℝ) (t : ℝ) :=
  (∫ x, opticalProbeRoot A t x ∂μ) * (∫ x, (opticalProbeRoot A t x)⁻¹ ∂μ)

def transverseMomentProduct (A : X → ℝ) (t : ℝ) :=
  (∫ x, opticalProbeRoot A t x ∂μ) * (∫ x, A x / opticalProbeRoot A t x ∂μ)

private theorem integrable_uniform {f : X → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall
    (fun x => by simpa only [Real.norm_eq_abs] using hB x))

omit [MeasurableSpace X] in
private theorem root_bounds {A : X → ℝ} {M t : ℝ} (ht : 0 < t)
    (hA : ∀ x, 0 ≤ A x ∧ A x ≤ M) (hM : 0 ≤ M) (x : X) :
    t ≤ opticalProbeRoot A t x ∧ opticalProbeRoot A t x ≤ t+M+1 := by
  unfold opticalProbeRoot
  refine ⟨(Real.le_sqrt' ht).mpr (by linarith [(hA x).1]), Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩⟩
  nlinarith [(hA x).2,mul_nonneg ht.le hM,sq_nonneg M]

private theorem optical_moment_data (A : X → ℝ) {M t : ℝ} (ht : 0 < t)
    (hA : ∀ x, 0 ≤ A x ∧ A x ≤ M) (hM : 0 ≤ M) (hAm : Measurable A) :
    let S := opticalProbeRoot A t
    (∀ x, 0 < S x) ∧ Integrable S μ ∧ Integrable (fun x => (S x)⁻¹) μ ∧
      Integrable (fun x => S x^2) μ ∧ Integrable (fun x => A x/S x) μ := by
  let S := opticalProbeRoot A t
  have hS (x : X) : t ≤ S x ∧ S x ≤ t+M+1 := root_bounds ht hA hM x
  have hpos (x : X) : 0 < S x := ht.trans_le (hS x).1
  have hMeas : Measurable S := Real.continuous_sqrt.measurable.comp (hAm.add measurable_const)
  have hr (x : X) : (S x)⁻¹ ≤ t⁻¹ := inv_le_inv₀ (hpos x) ht |>.mpr (hS x).1
  refine ⟨hpos,?_,?_,?_,?_⟩
  · exact integrable_uniform μ hMeas (fun x => (abs_of_pos (hpos x)).symm ▸ (hS x).2)
  · apply integrable_uniform μ (B := t⁻¹) hMeas.inv
    intro x
    change |(S x)⁻¹| ≤ t⁻¹
    rw [abs_of_nonneg (inv_nonneg.mpr (hpos x).le)]
    exact hr x
  · apply integrable_uniform μ (hMeas.pow_const (2 : ℕ))
    intro x
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (hpos x).le (by linarith)).mpr (hS x).2
  · apply integrable_uniform μ (B := M*t⁻¹) (hAm.div hMeas)
    intro x
    change |A x/S x| ≤ M*t⁻¹
    rw [abs_of_nonneg (div_nonneg (hA x).1 (hpos x).le),div_eq_mul_inv]
    exact mul_le_mul (hA x).2 (hr x) (inv_nonneg.mpr (hpos x).le) hM

private theorem optical_products_sandwich (A : X → ℝ) {M t : ℝ} (ht : 0 < t)
    (hA : ∀ x, 0 ≤ A x ∧ A x ≤ M) (hM : 0 ≤ M) (hAm : Measurable A) :
    axialMomentProduct μ A t ≤ (t+M+1)/t ∧
      (t*(∫ x, A x ∂μ))/(t+M+1) ≤ transverseMomentProduct μ A t := by
  let S := opticalProbeRoot A t
  let m := ∫ x, S x ∂μ
  obtain ⟨hs,hi,hr,_,hdiv⟩ := optical_moment_data μ A ht hA hM hAm
  have hSm (x : X) : t ≤ S x ∧ S x ≤ t+M+1 := root_bounds ht hA hM x
  have hml : t ≤ m := by
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const t) hi (fun x => (hSm x).1)
  have hmu : m ≤ t+M+1 := by
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hi (integrable_const (t+M+1)) (fun x => (hSm x).2)
  have hri : (∫ x, (S x)⁻¹ ∂μ) ≤ t⁻¹ := by
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hr (integrable_const t⁻¹) (fun x =>
        (inv_le_inv₀ (hs x) ht).mpr (hSm x).1)
  have hri₀ : 0 ≤ ∫ x, (S x)⁻¹ ∂μ := integral_nonneg (fun x => inv_nonneg.mpr (hs x).le)
  constructor
  · change m*(∫ x, (S x)⁻¹ ∂μ) ≤ _
    rw [div_eq_mul_inv]
    exact mul_le_mul hmu hri hri₀ (by linarith)
  · have hAi : Integrable A μ := integrable_uniform μ hAm
      (fun x => by rw [abs_of_nonneg (hA x).1]; exact (hA x).2)
    have hquot : (∫ x, A x ∂μ)/(t+M+1) ≤ ∫ x, A x/S x ∂μ := by
      rw [← integral_div]
      apply integral_mono (hAi.div_const _) hdiv
      intro x
      exact div_le_div_of_nonneg_left (hA x).1 (hs x) (hSm x).2
    have hAn : 0 ≤ ∫ x, A x ∂μ := integral_nonneg (fun x => (hA x).1)
    change (t*(∫ x, A x ∂μ))/(t+M+1) ≤ m*(∫ x, A x/S x ∂μ)
    rw [mul_div_assoc]
    exact mul_le_mul hml hquot (div_nonneg hAn (by linarith)) (ht.le.trans hml)

/-- Taking the two negative levels `-1` and `-t²` separates both normalized target products. -/
theorem optical_moment_products_separate (A : X → ℝ) {M : ℝ}
    (hA : ∀ x, 0 ≤ A x ∧ A x ≤ M) (hM : 0 ≤ M) (hAm : Measurable A)
    (hnon : ∀ c : ℝ, ¬A =ᵐ[μ] fun _ => c) :
    ∃ t : ℝ, 1 < t ∧ axialMomentProduct μ A t < axialMomentProduct μ A 1 ∧
      transverseMomentProduct μ A 1 < transverseMomentProduct μ A t := by
  let S := opticalProbeRoot A 1
  have hS (x : X) : A x = S x^2 - 1 := by
    dsimp [S,opticalProbeRoot]
    rw [Real.sq_sqrt (by linarith [(hA x).1])]
    ring
  have hsn (c : ℝ) : ¬S =ᵐ[μ] fun _ => c := by
    intro hx
    apply hnon (c^2-1)
    filter_upwards [hx] with x hx'
    rw [hS x,hx']
  obtain ⟨hs,hi,hr,hsq,_⟩ := optical_moment_data μ A (by norm_num : (0 : ℝ) < 1) hA hM hAm
  let ma := axialMomentProduct μ A 1
  let mt := transverseMomentProduct μ A 1
  let EA := ∫ x, A x ∂μ
  have hm₁ : 1 < ma := reciprocal_moment_product_gt_one μ S hs hi hr hsn
  have hm₂ : mt < EA := weighted_reciprocal_product_lt_mean μ S A zero_lt_one hs hS hi hr hsq hsn
  let K := M+1
  let t := max 1 (max (K/(ma-1)) (K*|mt|/(EA-mt)))+1
  have ht : 1 < t := by unfold t; have := le_max_left (1:ℝ) (max (K/(ma-1)) (K*|mt|/(EA-mt))); linarith
  have hta : K/(ma-1) < t := by
    have h := (le_max_left (K/(ma-1)) (K*|mt|/(EA-mt))).trans (le_max_right (1:ℝ) _)
    dsimp only [t]
    linarith
  have htt : K*|mt|/(EA-mt) < t := by
    have h := (le_max_right (K/(ma-1)) (K*|mt|/(EA-mt))).trans (le_max_right (1:ℝ) _)
    dsimp only [t]
    linarith
  obtain ⟨ha,htrans⟩ := optical_products_sandwich μ A (by linarith : 0 < t) hA hM hAm
  refine ⟨t,ht,ha.trans_lt ?_,lt_of_lt_of_le ?_ htrans⟩
  · change (t+M+1)/t < ma
    apply (div_lt_iff₀ (by linarith : 0 < t)).mpr
    have hl := (div_lt_iff₀ (sub_pos.mpr hm₁)).mp hta
    dsimp only [K] at hl
    linarith
  · change mt < t*EA/(t+M+1)
    apply (lt_div_iff₀ (by linarith : 0 < t+M+1)).mpr
    have hl := (div_lt_iff₀ (sub_pos.mpr hm₂)).mp htt
    have hb := mul_le_mul_of_nonneg_left (le_abs_self mt) (show 0 ≤ K by dsimp [K]; linarith)
    dsimp only [K] at hl hb
    linarith


end PeriodicAcoustic.Remark098
