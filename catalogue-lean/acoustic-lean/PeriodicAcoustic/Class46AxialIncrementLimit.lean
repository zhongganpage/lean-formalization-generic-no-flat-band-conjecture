import PeriodicAcoustic.Class46AxialWeakStarCompactness
import PeriodicAcoustic.FourierDifferentiation

/-! Fixed axial translations preserve the weak-star limit topology.
The increment bounds survive and the pointwise value bounds can be
restored by changing the representative on a null set. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class46

attribute [local instance] circleHaarMeasureSpace
local instance AxialIncrementLimitCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance AxialIncrementLimitCircleHaar : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

local notation "μc" => (volume : Measure Cell)

private theorem integral_translate_first_factor (f φ : Cell → ℂ) (y : Cell) :
    (∫ x, f (x+y)*φ x ∂μc) = ∫ x, f x*φ (x+-y) ∂μc := by
  rw [← integral_add_right_eq_self (μ := μc) (fun x => f x*φ (x+-y)) y]
  simp [add_assoc]

private theorem tendsto_setIntegral_of_axialWeakStar
    (α : ℕ → Cell → ℝ) (α₀ : Cell → ℝ)
    (hα : ∀ j, Integrable (α j) μc) (hα₀ : Integrable α₀ μc)
    (hWeak : ∀ φ : Cell → ℂ, Integrable φ μc →
      Tendsto (fun j => ∫ x, ((α j x-α₀ x : ℝ):ℂ)*φ x ∂μc) atTop (𝓝 0))
    (S : Set Cell) (hS : MeasurableSet S) :
    Tendsto (fun j => ∫ x in S, α j x ∂μc) atTop (𝓝 (∫ x in S, α₀ x ∂μc)) := by
  let φ := S.indicator (fun _ : Cell => (1:ℂ))
  have hφ : Integrable φ μc := (integrable_const 1).indicator hS
  have he (j : ℕ) : (∫ x, ((α j x-α₀ x : ℝ):ℂ)*φ x ∂μc) =
      ((∫ x in S, α j x ∂μc)-(∫ x in S, α₀ x ∂μc) : ℝ) := by
    have hI : (∫ x, ((α j x-α₀ x : ℝ):ℂ)*φ x ∂μc) = ∫ x in S, ((α j x-α₀ x : ℝ):ℂ) ∂μc := by
      rw [← integral_indicator hS]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ S <;> simp [φ,hx]
    rw [hI,integral_complex_ofReal]
    exact congrArg Complex.ofReal (integral_sub (hα j).integrableOn hα₀.integrableOn)
  have h := (Complex.continuous_re.tendsto 0).comp (hWeak φ hφ)
  have h' : Tendsto (fun j => (∫ x in S, α j x ∂μc)-(∫ x in S, α₀ x ∂μc)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,he,Complex.ofReal_re,Complex.zero_re] using h
  simpa only [sub_add_cancel,zero_add] using h'.add_const (∫ x in S, α₀ x ∂μc)

set_option maxHeartbeats 1200000 in
/-- A fixed axial increment bound holds almost everywhere for the
weak-star limit if it holds almost everywhere for every input. -/
theorem axialIncrement_ae_of_weakStar
    (α : ℕ → Cell → ℝ) (α₀ : Cell → ℝ)
    (hα : ∀ j, Integrable (α j) μc) (hα₀ : Integrable α₀ μc)
    (hWeak : ∀ φ : Cell → ℂ, Integrable φ μc →
      Tendsto (fun j => ∫ x, ((α j x-α₀ x : ℝ):ℂ)*φ x ∂μc) atTop (𝓝 0))
    {L : ℝ} (hInc : ∀ j (t : ℝ), ∀ᵐ x ∂μc,
      |α j (x+coordinateShift 0 t)-α j x| ≤ L*|t|) :
    ∀ t : ℝ, ∀ᵐ x ∂μc, |α₀ (x+coordinateShift 0 t)-α₀ x| ≤ L*|t| := by
  intro t
  let y := coordinateShift 0 t
  let f (j : ℕ) (x : Cell) := α j (x+y)
  let g (x : Cell) := α₀ (x+y)
  have hf (j : ℕ) : Integrable (f j) μc :=
    (measurePreserving_add_right μc y).integrable_comp_of_integrable (hα j)
  have hg : Integrable g μc :=
    (measurePreserving_add_right μc y).integrable_comp_of_integrable hα₀
  have hShift (φ : Cell → ℂ) (hφ : Integrable φ μc) :
      Tendsto (fun j => ∫ x, ((f j x-g x : ℝ):ℂ)*φ x ∂μc) atTop (𝓝 0) := by
    have h' := hWeak (fun x => φ (x+-y))
      ((measurePreserving_add_right μc (-y)).integrable_comp_of_integrable hφ)
    have he (j : ℕ) :
        (∫ x, ((f j x-g x : ℝ):ℂ)*φ x ∂μc) =
        ∫ x, ((α j x-α₀ x : ℝ):ℂ)*φ (x+-y) ∂μc :=
      integral_translate_first_factor (fun x => ((α j x-α₀ x : ℝ):ℂ)) φ y
    simpa only [he] using h'
  let F (j : ℕ) (x : Cell) := f j x-α j x
  let G (x : Cell) := g x-α₀ x
  have hFi (j : ℕ) : Integrable (F j) μc := (hf j).sub (hα j)
  have hGi : Integrable G μc := hg.sub hα₀
  have hSet (S : Set Cell) (hS : MeasurableSet S) :
      Tendsto (fun j => ∫ x in S, F j x ∂μc) atTop (𝓝 (∫ x in S, G x ∂μc)) := by
    have h := (tendsto_setIntegral_of_axialWeakStar f g hf hg hShift S hS).sub
      (tendsto_setIntegral_of_axialWeakStar α α₀ hα hα₀ hWeak S hS)
    have hFint (j : ℕ) : (∫ x in S, F j x ∂μc) =
        (∫ x in S, f j x ∂μc)-(∫ x in S, α j x ∂μc) :=
      integral_sub (hf j).integrableOn (hα j).integrableOn
    have hGint : (∫ x in S, G x ∂μc) = (∫ x in S, g x ∂μc)-(∫ x in S, α₀ x ∂μc) :=
      integral_sub hg.integrableOn hα₀.integrableOn
    simpa only [hFint,hGint] using h
  let B := L*|t|
  have hUpper : ∀ᵐ x ∂μc, G x ≤ B := by
    apply ae_le_of_forall_setIntegral_le (g := fun _ => B) hGi (integrable_const B)
    intro S hS _
    exact le_of_tendsto (hSet S hS) (Eventually.of_forall fun j =>
      integral_mono_ae (hFi j).integrableOn (integrable_const B)
        (ae_restrict_of_ae ((hInc j t).mono fun _ hx => (abs_le.mp hx).2)))
  have hLower : ∀ᵐ x ∂μc, -B ≤ G x := by
    apply ae_le_of_forall_setIntegral_le (f := fun _ => -B) (integrable_const (-B)) hGi
    intro S hS _
    exact ge_of_tendsto (hSet S hS) (Eventually.of_forall fun j =>
      integral_mono_ae (integrable_const (-B)) (hFi j).integrableOn
        (ae_restrict_of_ae ((hInc j t).mono fun _ hx => (abs_le.mp hx).1)))
  exact (hLower.and hUpper).mono fun _ hx => abs_le.mpr hx

/-- Uniform value and axial increment bounds give a weak-star
subsequence whose limit representative has pointwise value bounds and
an a.e. increment bound at every fixed shift. -/
theorem exists_axialWeakStarLimit_subseq_of_ae_increments
    (α : ℕ → Cell → ℝ) {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hm : ∀ j, AEStronglyMeasurable (α j) μc)
    (hBounds : ∀ j, ∀ᵐ x ∂μc, a ≤ α j x ∧ α j x ≤ M)
    {L : ℝ} (hInc : ∀ j (t : ℝ), ∀ᵐ x ∂μc,
      |α j (x+coordinateShift 0 t)-α j x| ≤ L*|t|) :
    ∃ (α₀ : Cell → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ Integrable α₀ μc ∧
      (∀ x, a ≤ α₀ x ∧ α₀ x ≤ M) ∧
      (∀ t : ℝ, ∀ᵐ x ∂μc, |α₀ (x+coordinateShift 0 t)-α₀ x| ≤ L*|t|) ∧
      ∀ φ : Cell → ℂ, Integrable φ μc →
        Tendsto (fun j => ∫ x, ((α (σ j) x-α₀ x : ℝ) : ℂ)*φ x ∂μc) atTop (𝓝 0) := by
  obtain ⟨v,σ,hσ,hvi,hv,hWeak⟩ := exists_axialWeakStarLimit_subseq α ha hM hm hBounds
  have hαi (j : ℕ) : Integrable (α j) μc := (integrable_const M).mono' (hm j)
    ((hBounds j).mono fun x hx => by
      rw [Real.norm_eq_abs,abs_of_nonneg (ha.trans hx.1)]
      exact hx.2)
  have hvInc := axialIncrement_ae_of_weakStar (fun j => α (σ j)) v (fun j => hαi (σ j))
    hvi hWeak (fun j => hInc (σ j))
  obtain ⟨x,hx⟩ := hv.exists
  have haM : a ≤ M := hx.1.trans hx.2
  let α₀ (x : Cell) := max a (min M (v x))
  have he : v =ᵐ[μc] α₀ := hv.mono fun x hx => by simp [α₀,min_eq_right hx.2,max_eq_right hx.1]
  refine ⟨α₀,σ,hσ,hvi.congr he,fun x => ⟨le_max_left _ _,max_le haM (min_le_left _ _)⟩,?_,?_⟩
  · intro t
    filter_upwards [he,(measurePreserving_add_right μc (coordinateShift 0 t)).quasiMeasurePreserving.ae he,
      hvInc t] with x hx hxt hi
    exact hx ▸ hxt ▸ hi
  · intro φ hφ
    refine (hWeak φ hφ).congr' (Eventually.of_forall fun j => ?_)
    exact integral_congr_ae (he.mono fun x hx =>
      congrArg (fun u : ℝ => ((α (σ j) x-u : ℝ):ℂ)*φ x) hx)

end PeriodicAcoustic.Class46
