import PeriodicAcoustic.Class46AxialWeakLimitL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniform essential bounds upgrade weak L² subsequences to the
physical weak-star tests against every integrable function. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class46

attribute [local instance] circleHaarMeasureSpace
local instance AxialWeakStarCompactnessCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local notation "μc" => (volume : Measure Cell)

private theorem exists_memLp_two_integral_norm_sub_lt (φ : Cell → ℂ)
    (hφ : Integrable φ μc) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Cell → ℂ, MemLp ψ 2 μc ∧ (∫ x, ‖φ x-ψ x‖ ∂μc) < ε := by
  let g := hφ.aestronglyMeasurable.mk φ
  have hg : StronglyMeasurable g := hφ.aestronglyMeasurable.stronglyMeasurable_mk
  have hEq : φ =ᵐ[μc] g := hφ.aestronglyMeasurable.ae_eq_mk
  have hgI : Integrable g μc := hφ.congr hEq
  let S (n : ℕ) := {x : Cell | ‖g x‖ ≤ (n:ℝ)}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le hg.measurable.norm measurable_const
  let ψ (n : ℕ) := (S n).indicator g
  have hψ (n : ℕ) : StronglyMeasurable (ψ n) := hg.indicator (hS n)
  have hψLp (n : ℕ) : MemLp (ψ n) 2 μc := MemLp.of_bound (hψ n).aestronglyMeasurable n
    (Eventually.of_forall fun x => by
      by_cases hx : x ∈ S n
      · change ‖g x‖ ≤ (n:ℝ) at hx
        have hx' : x ∈ S n := hx
        simpa only [ψ,indicator_of_mem hx'] using hx
      · simp [ψ,indicator_of_notMem hx])
  have hLimit : Tendsto (fun n => ∫ x, ‖g x-ψ n x‖ ∂μc) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μc)
      (F := fun n : ℕ => fun x => ‖g x-ψ n x‖) (f := fun _ => (0:ℝ)) (fun x => ‖g x‖)
      (Eventually.of_forall fun n => (hg.sub (hψ n)).norm.aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun x => by
        by_cases hx : x ∈ S n <;> simp [ψ,hx]) hgI.norm (Eventually.of_forall fun x => by
        obtain ⟨N,hN⟩ := exists_nat_ge ‖g x‖
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop N] with n hn
        have hx : x ∈ S n := hN.trans (by exact_mod_cast hn)
        simp [ψ,hx])
    simpa only [integral_zero] using h
  obtain ⟨n,hn⟩ := (hLimit.eventually (Iio_mem_nhds hε)).exists
  refine ⟨ψ n,hψLp n,?_⟩
  have he : (∫ x, ‖φ x-ψ n x‖ ∂μc) = ∫ x, ‖g x-ψ n x‖ ∂μc :=
    integral_congr_ae (hEq.mono fun x hx => congrArg (fun z : ℂ => ‖z-ψ n x‖) hx)
  exact he ▸ hn

private theorem norm_integral_mul_sub_le (f φ ψ : Cell → ℂ) {M : ℝ}
    (hf : AEStronglyMeasurable f μc) (hM : ∀ᵐ x ∂μc, ‖f x‖ ≤ M)
    (hφ : Integrable φ μc) (hψ : Integrable ψ μc) :
    ‖(∫ x, f x*φ x ∂μc) - (∫ x, f x*ψ x ∂μc)‖ ≤
      M*∫ x, ‖φ x-ψ x‖ ∂μc := by
  rw [← integral_sub (hφ.bdd_mul hf hM) (hψ.bdd_mul hf hM),← integral_const_mul]
  apply norm_integral_le_of_norm_le (((hφ.sub hψ).norm).const_mul M)
  exact hM.mono fun x hx => by
    change ‖f x*φ x-f x*ψ x‖ ≤ M*‖φ x-ψ x‖
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- A common essential bound makes convergence against L² tests
equivalent to convergence against arbitrary integrable tests. -/
theorem tendsto_pairing_of_weakL2_of_ae_bound
    (f : ℕ → Cell → ℂ) (g : Cell → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ j, AEStronglyMeasurable (f j) μc) (hg : AEStronglyMeasurable g μc)
    (hfb : ∀ j, ∀ᵐ x ∂μc, ‖f j x‖ ≤ M) (hgb : ∀ᵐ x ∂μc, ‖g x‖ ≤ M)
    (hWeak : ∀ ψ : Cell → ℂ, MemLp ψ 2 μc →
      Tendsto (fun j => ∫ x, f j x*ψ x ∂μc) atTop (𝓝 (∫ x, g x*ψ x ∂μc)))
    (φ : Cell → ℂ) (hφ : Integrable φ μc) :
    Tendsto (fun j => ∫ x, f j x*φ x ∂μc) atTop (𝓝 (∫ x, g x*φ x ∂μc)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(3*(M+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨ψ,hψ,hClose⟩ := exists_memLp_two_integral_norm_sub_lt φ hφ hδ
  have hψI : Integrable ψ μc := hψ.integrable (by norm_num)
  have hSmall : M*(∫ x, ‖φ x-ψ x‖ ∂μc) ≤ ε/3 := by
    calc
      _ ≤ M*δ := mul_le_mul_of_nonneg_left hClose.le hM
      _ ≤ ε/3 := by
        dsimp only [δ]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity : 0 < 3*(M+1))).mpr
        linarith only [hε]
  have hMid := Metric.tendsto_nhds.mp (hWeak ψ hψ) _ (div_pos hε (by norm_num : 0 < (3:ℝ)))
  filter_upwards [hMid] with j hj
  have hLeft := (norm_integral_mul_sub_le (f j) φ ψ (hf j) (hfb j) hφ hψI).trans hSmall
  have hRight := (norm_integral_mul_sub_le g φ ψ hg hgb hφ hψI).trans hSmall
  have h := (dist_triangle (∫ x, f j x*φ x ∂μc) (∫ x, f j x*ψ x ∂μc)
    (∫ x, g x*φ x ∂μc)).trans (add_le_add (le_refl _)
      (dist_triangle (∫ x, f j x*ψ x ∂μc) (∫ x, g x*ψ x ∂μc) (∫ x, g x*φ x ∂μc)))
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,dist_comm (∫ x, g x*ψ x ∂μc),
    dist_eq_norm] at h
  rw [dist_eq_norm] at hj ⊢
  linarith only [h,hj,hLeft,hRight]

/-- Uniformly bounded real axial coefficients with a common lower
bound have a weak-star subsequence whose limit keeps both bounds.
The output uses the complex L¹ difference tests of the physical
norm-resolvent theorem. -/
theorem exists_axialWeakStarLimit_subseq
    (α : ℕ → Cell → ℝ) {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hm : ∀ j, AEStronglyMeasurable (α j) μc)
    (hBounds : ∀ j, ∀ᵐ x ∂μc, a ≤ α j x ∧ α j x ≤ M) :
    ∃ (α₀ : Cell → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ Integrable α₀ μc ∧
      (∀ᵐ x ∂μc, a ≤ α₀ x ∧ α₀ x ≤ M) ∧
      ∀ φ : Cell → ℂ, Integrable φ μc →
        Tendsto (fun j => ∫ x, ((α (σ j) x-α₀ x : ℝ) : ℂ)*φ x ∂μc) atTop (𝓝 0) := by
  obtain ⟨α₀,σ,hσ,hα₀,hBounds₀,hWeak⟩ := exists_axialWeakLimitL2_subseq α ha hM hm hBounds
  let f (j : ℕ) (x : Cell) := (α (σ j) x : ℂ)
  let g (x : Cell) := (α₀ x : ℂ)
  have hf (j : ℕ) : AEStronglyMeasurable (f j) μc :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hm (σ j))
  have hg : AEStronglyMeasurable g μc :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hα₀.aestronglyMeasurable
  have hNorm {r : ℝ} (hr : a ≤ r ∧ r ≤ M) : ‖(r : ℂ)‖ ≤ M := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha.trans hr.1)]
    exact hr.2
  have hfb (j : ℕ) : ∀ᵐ x ∂μc, ‖f j x‖ ≤ M := (hBounds (σ j)).mono fun _ hx => hNorm hx
  have hgb : ∀ᵐ x ∂μc, ‖g x‖ ≤ M := hBounds₀.mono fun _ hx => hNorm hx
  refine ⟨α₀,σ,hσ,hα₀,hBounds₀,fun φ hφ => ?_⟩
  have h := (tendsto_pairing_of_weakL2_of_ae_bound f g hM hf hg hfb hgb hWeak φ hφ).sub_const
    (∫ x, g x*φ x ∂μc)
  rw [sub_self] at h
  have hDiff (j : ℕ) : (∫ x, ((α (σ j) x-α₀ x : ℝ) : ℂ)*φ x ∂μc) =
      (∫ x, f j x*φ x ∂μc)-(∫ x, g x*φ x ∂μc) := by
    simp only [Complex.ofReal_sub,sub_mul]
    exact integral_sub (hφ.bdd_mul (hf j) (hfb j)) (hφ.bdd_mul hg hgb)
  simpa only [hDiff] using h

end PeriodicAcoustic.Class46
