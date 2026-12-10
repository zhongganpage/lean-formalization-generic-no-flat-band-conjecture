import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Passage from a polynomial identity of vector measures to the continuous
test identity, without any eigenvalue or eigenvector labelling. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace PeriodicAcoustic

theorem continuous_test_transfer_of_polynomial_moments {X : Type*} [MeasurableSpace X] (η : Measure X)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ν : X → Measure ℝ) [∀ x, IsFiniteMeasure (ν x)]
    (L U : ℝ) (hμ : ∀ᵐ y ∂μ, y ∈ Icc L U) (hν : ∀ x, ∀ᵐ y ∂ν x, y ∈ Icc L U)
    (hIμ : ∀ g : ℝ → ℝ, Continuous g → Integrable g μ)
    (hIν : ∀ x (g : ℝ → ℝ), Continuous g → Integrable g (ν x))
    (hmass : Integrable (fun x => (ν x).real univ) η)
    (hmeas : ∀ P : Polynomial ℝ, AEStronglyMeasurable (fun x => ∫ y, P.eval y ∂ν x) η)
    (hpoly : ∀ P : Polynomial ℝ, ∫ y, P.eval y ∂μ = ∫ x, (∫ y, P.eval y ∂ν x) ∂η)
    (f : ℝ → ℝ) (hf : Continuous f) :
    AEStronglyMeasurable (fun x => ∫ y, f y ∂ν x) η ∧
      ∫ y, f y ∂μ = ∫ x, (∫ y, f y ∂ν x) ∂η := by
  classical
  let δ (n : ℕ) := (1/2 : ℝ)^n
  have hd (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  choose P hP using fun n : ℕ => exists_polynomial_near_of_continuousOn L U f hf.continuousOn (δ n) (hd n)
  have hz : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have lim (σ : Measure ℝ) [IsFiniteMeasure σ] (hs : ∀ᵐ y ∂σ, y ∈ Icc L U)
      (hi : ∀ g : ℝ → ℝ, Continuous g → Integrable g σ) :
      Tendsto (fun n => ∫ y, (P n).eval y ∂σ) atTop (𝓝 (∫ y, f y ∂σ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (show Tendsto (fun n => δ n * σ.real univ) atTop (𝓝 0) by simpa only [zero_mul] using hz.mul_const (σ.real univ))
    rw [← integral_sub (hi _ (P n).continuous) (hi _ hf)]
    exact norm_integral_le_of_norm_le_const (hs.mono fun y hy => (hP n y hy).le)
  let C := ‖(⟨fun y : Icc L U => f y, hf.comp continuous_subtype_val⟩ : C(Icc L U,ℝ))‖
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ Icc L U) : ‖(P n).eval y‖ ≤ C+1 := by
    have hδ : δ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hfy : ‖f y‖ ≤ C :=
      (⟨fun y : Icc L U => f y, hf.comp continuous_subtype_val⟩ : C(Icc L U,ℝ)).norm_coe_le_norm ⟨y,hy⟩
    calc _ ≤ ‖(P n).eval y-f y‖ + ‖f y‖ := by simpa only [sub_add_cancel] using norm_add_le ((P n).eval y-f y) (f y)
         _ ≤ _ := by linarith only [(show ‖(P n).eval y - f y‖ < δ n from hP n y hy),hfy,hδ]
  have houter := tendsto_integral_of_dominated_convergence (μ := η) (fun x => (C+1)*(ν x).real univ)
    (fun n => hmeas (P n)) (hmass.const_mul _) (fun n => Eventually.of_forall fun x =>
        norm_integral_le_of_norm_le_const ((hν x).mono (fun y hy => hb n y hy)))
    (Eventually.of_forall (fun x => lim (ν x) (hν x) (hIν x)))
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => hmeas (P n))
    (Eventually.of_forall (fun x => lim (ν x) (hν x) (hIν x))),
    tendsto_nhds_unique (lim μ hμ hIμ) (houter.congr' (Eventually.of_forall fun n => (hpoly (P n)).symm))⟩

/-- Continuous-test transfer identifies the mass of *every* closed set,
including compact null test sets. -/
theorem closed_set_transfer_of_continuous_tests {X : Type*} [MeasurableSpace X] (η : Measure X)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ν : X → Measure ℝ) [∀ x, IsFiniteMeasure (ν x)]
    (hmass : Integrable (fun x => (ν x).real univ) η)
    (h : ∀ (f : ℝ → ℝ), Continuous f → AEStronglyMeasurable (fun x => ∫ y, f y ∂ν x) η ∧
      ∫ y, f y ∂μ = ∫ x, (∫ y, f y ∂ν x) ∂η) {F : Set ℝ} (hF : IsClosed F) :
    μ.real F = ∫ x, (ν x).real F ∂η := by
  let δ (n : ℕ) := (1/2 : ℝ)^n
  have hd (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hz : Tendsto δ atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let f (n : ℕ) (y : ℝ) : ℝ := thickenedIndicator (hd n) F y
  have hf (n : ℕ) : Continuous (f n) := NNReal.continuous_coe.comp (thickenedIndicator (hd n) F).continuous
  have hb (n : ℕ) (y : ℝ) : ‖f n y‖ ≤ 1 := by
    change ‖(thickenedIndicator (hd n) F y : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast thickenedIndicator_le_one (hd n) F y
  have hlim (σ : Measure ℝ) [IsFiniteMeasure σ] : Tendsto (fun n => ∫ y, f n y ∂σ) atTop (𝓝 (σ.real F)) :=
    tendsto_integral_thickenedIndicator_of_isClosed σ hF hd hz
  have houter := tendsto_integral_of_dominated_convergence (μ := η) (fun x => (ν x).real univ)
    (fun n => (h (f n) (hf n)).1) hmass
    (fun n => Eventually.of_forall (fun x => by simpa only [one_mul] using
      (norm_integral_le_of_norm_le_const (μ := ν x) (Eventually.of_forall (hb n)))))
    (Eventually.of_forall fun x => hlim (ν x))
  exact tendsto_nhds_unique (hlim μ) (houter.congr' (Eventually.of_forall fun n => (h (f n) (hf n)).2.symm))

theorem closed_null_of_ae_fibre_null {X : Type*} [MeasurableSpace X] (η : Measure X)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ν : X → Measure ℝ) [∀ x, IsFiniteMeasure (ν x)]
    (hmass : Integrable (fun x => (ν x).real univ) η)
    (h : ∀ (f : ℝ → ℝ), Continuous f → AEStronglyMeasurable (fun x => ∫ y, f y ∂ν x) η ∧
      ∫ y, f y ∂μ = ∫ x, (∫ y, f y ∂ν x) ∂η) {F : Set ℝ} (hF : IsClosed F)
    (hzero : ∀ᵐ x ∂η, ν x F = 0) : μ F = 0 := by
  have hreal := closed_set_transfer_of_continuous_tests η μ ν hmass h hF
  have he : (fun x => (ν x).real F) =ᵐ[η] fun _ => 0 := hzero.mono fun x hx => by simp [Measure.real_def,hx]
  rw [integral_congr_ae he, integral_zero] at hreal
  exact (measureReal_eq_zero_iff (measure_ne_top μ F)).mp hreal

end PeriodicAcoustic
