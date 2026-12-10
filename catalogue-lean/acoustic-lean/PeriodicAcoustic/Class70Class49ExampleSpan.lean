import PeriodicAcoustic.Class70Class49LayeredExample
import PeriodicAcoustic.SmoothPassiveSolenoidalReduction

/-! The literal moving-shape tensor retains three independent physical Fourier
frequencies from its unchanged axial coefficient. -/

noncomputable section

namespace PeriodicAcoustic.Class70

theorem class49MovingShapeField_axial_fourierCoeff (η d ν : ℝ) (q : Index) :
    fieldFourierCoeff (class49MovingShapeField η d ν) q 0 0 =
      Class49.tensor.coefficient q 0 0 := by
  unfold fieldFourierCoeff
  simp only [class49MovingShapeField_axial, ← Class49.field_axial]
  exact Class49.tensor.coefficient_eq_integral q 0 0

theorem class49MovingShapeField_full_spatial_fourier_span (η d ν : ℝ) :
    Submodule.span ℝ {v : Phase | ∃ q : Index, v = (fun i => (q i : ℝ)) ∧
      ∃ i j, fieldFourierCoeff (class49MovingShapeField η d ν) q i j ≠ 0} = ⊤ := by
  let K : Set Phase := {v | ∃ q : Index, v = (fun i => (q i : ℝ)) ∧
    ∃ i j, fieldFourierCoeff (class49MovingShapeField η d ν) q i j ≠ 0}
  let v₀ : Phase := ![1,0,0]
  let v₁ : Phase := ![0,1,0]
  let v₂ : Phase := ![0,1,1]
  have h0 : v₀ ∈ K := by
    refine ⟨Class49.freq 3, ?_, 0, 0, ?_⟩
    · rw [show Class49.freq 3 = Class49.g 1 0 0 from rfl]
      funext i
      fin_cases i <;> norm_num [v₀,Class49.g]
    · rw [class49MovingShapeField_axial_fourierCoeff,Class49.coefficient_stored]
      intro h
      have hz := congrArg Complex.re h
      change (-15 : ℝ)/200 = 0 at hz
      norm_num at hz
  have h1 : v₁ ∈ K := by
    refine ⟨Class49.freq 0, ?_, 0, 0, ?_⟩
    · funext i
      fin_cases i <;> norm_num [v₁,Class49.freq,Class49.g]
    · rw [class49MovingShapeField_axial_fourierCoeff,Class49.coefficient_stored]
      intro h
      have hz := congrArg Complex.re h
      change (-60 : ℝ)/200 = 0 at hz
      norm_num at hz
  have h2 : v₂ ∈ K := by
    refine ⟨Class49.freq 1, ?_, 0, 0, ?_⟩
    · funext i
      fin_cases i <;> norm_num [v₂,Class49.freq,Class49.g]
    · rw [class49MovingShapeField_axial_fourierCoeff,Class49.coefficient_stored]
      intro h
      have hz := congrArg Complex.re h
      change (-5 : ℝ)/200 = 0 at hz
      norm_num at hz
  change Submodule.span ℝ K = ⊤
  apply top_unique
  intro v _
  have hv : v = (v 0) • v₀ + (v 1-v 2) • v₁ + (v 2) • v₂ := by
    funext i
    fin_cases i <;> simp [v₀,v₁,v₂,Pi.add_apply,smul_eq_mul]
  rw [hv]
  exact ((Submodule.span ℝ K).add_mem
    ((Submodule.span ℝ K).add_mem ((Submodule.span ℝ K).smul_mem _ (Submodule.subset_span h0))
      ((Submodule.span ℝ K).smul_mem _ (Submodule.subset_span h1)))
    ((Submodule.span ℝ K).smul_mem _ (Submodule.subset_span h2)))

end PeriodicAcoustic.Class70
