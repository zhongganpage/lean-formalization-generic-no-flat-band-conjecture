import PeriodicAcoustic.Class46WeakL2Compactness
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! A positive bounded sequence of real axial profiles has a weak
L² limit that retains the essential lower and upper bounds. -/

noncomputable section

open Complex Filter MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace Topology

namespace PeriodicAcoustic.Class46

attribute [local instance] circleHaarMeasureSpace
local instance AxialWeakLimitL2CircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local notation "μc" => (volume : Measure Cell)

private theorem integral_mul_indicator_one (s : Set Cell) (hs : MeasurableSet s)
    (f : Cell → ℂ) :
    (∫ x, f x * s.indicator (fun _ => (1:ℂ)) x ∂μc) = ∫ x in s, f x ∂μc := by
  rw [← integral_indicator hs]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ s <;> simp [hx]

set_option maxHeartbeats 2000000 in
/-- A real axial sequence with a uniform positive lower bound and
finite upper bound has a subsequential limit that retains those bounds,
with convergence against all complex L² tests. -/
theorem exists_axialWeakLimitL2_subseq
    (α : ℕ → Cell → ℝ) {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hm : ∀ j, AEStronglyMeasurable (α j) μc)
    (hBounds : ∀ j, ∀ᵐ x ∂μc, a ≤ α j x ∧ α j x ≤ M) :
    ∃ (α₀ : Cell → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ Integrable α₀ μc ∧
      (∀ᵐ x ∂μc, a ≤ α₀ x ∧ α₀ x ≤ M) ∧
      ∀ φ : Cell → ℂ, MemLp φ 2 μc →
        Tendsto (fun j => ∫ x, (α (σ j) x : ℂ)*φ x ∂μc) atTop
          (𝓝 (∫ x, (α₀ x : ℂ)*φ x ∂μc)) := by
  have hNorm (j : ℕ) : ∀ᵐ x ∂μc, ‖(α j x : ℂ)‖ ≤ M := (hBounds j).mono fun x hx => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha.trans hx.1)]
    exact hx.2
  have hLp (j : ℕ) : MemLp (fun x => (α j x : ℂ)) 2 μc :=
    MemLp.of_bound (Complex.continuous_ofReal.comp_aestronglyMeasurable (hm j)) M (hNorm j)
  let u (j : ℕ) : CellL2 := (hLp j).toLp _
  have hu (j : ℕ) : ‖u j‖ ≤ M := by
    have hBound : ∀ᵐ x ∂μc, ‖u j x‖ ≤ M := by
      filter_upwards [(hLp j).coeFn_toLp,hNorm j] with x hx h
      change u j x = (α j x : ℂ) at hx
      rw [hx]
      exact h
    simpa only [measureUnivNNReal,measure_univ,ENNReal.toNNReal_one,NNReal.coe_one,Real.one_rpow,one_mul]
      using Lp.norm_le_of_ae_bound hM hBound
  obtain ⟨v,σ,hσ,ht⟩ := exists_cellL2_weak_subseq u hu
  let α₀ (x : Cell) := (v x).re
  have hVi : Integrable (fun x => v x) μc := (Lp.memLp v).integrable (by norm_num)
  have hα₀i : Integrable α₀ μc := hVi.re
  have hPair (φ : Cell → ℂ) (hφ : MemLp φ 2 μc) :
      Tendsto (fun j => ∫ x, (α (σ j) x : ℂ)*φ x ∂μc) atTop
        (𝓝 (∫ x, conj (v x)*φ x ∂μc)) := by
    let w : CellL2 := hφ.toLp φ
    have hLeft (j : ℕ) : inner ℂ (u (σ j)) w = ∫ x, (α (σ j) x : ℂ)*φ x ∂μc := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hLp (σ j)).coeFn_toLp,hφ.coeFn_toLp] with x hx hy
      change (u (σ j)) x = (α (σ j) x : ℂ) at hx
      change w x = φ x at hy
      simp only [hx,hy,RCLike.inner_apply,Complex.conj_ofReal]
      exact mul_comm _ _
    have hRight : inner ℂ v w = ∫ x, conj (v x)*φ x ∂μc := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hφ.coeFn_toLp] with x hx
      change w x = φ x at hx
      simp only [hx,RCLike.inner_apply]
      exact mul_comm _ _
    simpa only [hLeft,hRight] using ht w
  have hSet (s : Set Cell) (hs : MeasurableSet s) :
      Tendsto (fun j => ∫ x in s, (α (σ j) x : ℂ) ∂μc) atTop
        (𝓝 (∫ x in s, conj (v x) ∂μc)) := by
    let φ := s.indicator (fun _ : Cell => (1:ℂ))
    have hφ : MemLp φ 2 μc := MemLp.of_bound
      (aestronglyMeasurable_const.indicator hs) 1 (Eventually.of_forall fun x => by
        by_cases hx : x ∈ s <;> simp [φ,hx])
    simpa only [φ,integral_mul_indicator_one s hs] using hPair φ hφ
  have hαi (j : ℕ) : Integrable (α j) μc :=
    (MemLp.of_bound (p := 2) (hm j) M ((hBounds j).mono fun x hx => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (ha.trans hx.1)] using hx.2)).integrable (by norm_num)
  have hRe (s : Set Cell) (hs : MeasurableSet s) :
      Tendsto (fun j => ∫ x in s, α (σ j) x ∂μc) atTop (𝓝 (∫ x in s, α₀ x ∂μc)) := by
    have h := (Complex.continuous_re.tendsto _).comp (hSet s hs)
    have hI : (∫ x in s, v x ∂μc).re = ∫ x in s, α₀ x ∂μc :=
      (integral_re hVi.integrableOn).symm
    simpa only [Function.comp_def,integral_complex_ofReal,Complex.ofReal_re,integral_conj,Complex.conj_re,hI]
      using h
  have hLower : ∀ᵐ x ∂μc, a ≤ α₀ x := by
    apply ae_le_of_forall_setIntegral_le (f := fun _ => a) (integrable_const a) hα₀i
    intro s hs _
    exact ge_of_tendsto (hRe s hs) (Eventually.of_forall fun j =>
      integral_mono_ae (integrable_const a) (hαi (σ j)).integrableOn
        (ae_restrict_of_ae ((hBounds (σ j)).mono fun _ hx => hx.1)))
  have hUpper : ∀ᵐ x ∂μc, α₀ x ≤ M := by
    apply ae_le_of_forall_setIntegral_le (g := fun _ => M) hα₀i (integrable_const M)
    intro s hs _
    exact le_of_tendsto (hRe s hs) (Eventually.of_forall fun j =>
      integral_mono_ae (hαi (σ j)).integrableOn (integrable_const M)
        (ae_restrict_of_ae ((hBounds (σ j)).mono fun _ hx => hx.2)))
  have hImag : (fun x => (v x).im) =ᵐ[μc] fun _ => 0 := by
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hVi.im.integrableOn)
      (fun _ _ _ => integrable_const 0)
    intro s hs _
    have h := (Complex.continuous_im.tendsto _).comp (hSet s hs)
    have hI' : (∫ x in s, v x ∂μc).im = ∫ x in s, (v x).im ∂μc :=
      (integral_im hVi.integrableOn).symm
    have hI : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (-(∫ x in s, (v x).im ∂μc))) := by
      simpa only [Function.comp_def,integral_complex_ofReal,Complex.ofReal_im,integral_conj,Complex.conj_im,hI']
        using h
    have hz := tendsto_nhds_unique hI tendsto_const_nhds
    change (∫ x in s, (v x).im ∂μc) = ∫ _ in s, (0:ℝ) ∂μc
    simpa only [integral_zero,neg_eq_zero] using hz
  refine ⟨α₀,σ,hσ,hα₀i,hLower.and hUpper,?_⟩
  intro φ hφ
  have hi : (∫ x, conj (v x)*φ x ∂μc) = ∫ x, (α₀ x : ℂ)*φ x ∂μc := by
    apply integral_congr_ae
    refine hImag.mono fun x hx => ?_
    have he : conj (v x) = (α₀ x : ℂ) := by
      apply Complex.ext <;> simp [α₀,hx]
    change conj (v x)*φ x = (α₀ x : ℂ)*φ x
    rw [he]
  rw [← hi]
  exact hPair φ hφ

end PeriodicAcoustic.Class46
