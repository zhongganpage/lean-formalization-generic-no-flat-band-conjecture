import PeriodicAcoustic.Class37ClosedSlopeFourier
import PeriodicAcoustic.Class37LaboratoryShear

/-! Exact finite Fourier closure in the laboratory coordinates. The
transported profile in Class 37 only requires smoothness. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff BigOperators

namespace PeriodicAcoustic.Class37

open Class31 Class43

/-- The mixed axial-transverse entry in the direction moved by the shear. -/
theorem laboratoryShearField_axial_mixed (α : Cell → ℝ) (ψ : UnitAddCircle → ℝ)
    (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ) (R : ℝ) (x : Cell) :
    laboratoryShearField α ψ G R x 0 1 =
      -(α x * realCoordinateDeriv 0 (fun y : Cell => ψ (y 0)) x) := by
  simp [laboratoryShearField,laboratoryAxialDirection,stationaryField,horizontalLift]

/-- Finite Fourier supports of the lifted laboratory scalar profiles and
the lifted layered entries imply finite Fourier support of every entry
of the laboratory tensor. -/
theorem laboratoryShearField_finiteRealFourier {α : Cell → ℝ} (hα : FiniteRealFourier α)
    {ψ : UnitAddCircle → ℝ} (hψ : FiniteRealFourier (fun x : Cell => ψ (x 0)))
    (hsψ : ContDiff ℝ ∞ (fun t : ℝ => ψ (t : UnitAddCircle)))
    (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, FiniteRealFourier (fun x : Cell => G (x 2) i j))
    (R : ℝ) (i j : Fin 3) :
    FiniteRealFourier (fun x => laboratoryShearField α ψ G R x i j) := by
  have hΨ : SmoothPeriodicScalar (fun x : Cell => (ψ (x 0) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hsψ.comp (contDiff_apply ℝ ℝ (0 : Fin 3)))
  have hd (i : Fin 3) : FiniteRealFourier (fun x => laboratoryAxialDirection ψ x i) := by
    fin_cases i
    · exact FiniteRealFourier.const 1
    · exact (finiteRealFourier_realCoordinateDeriv hψ hΨ 0).neg
    · exact FiniteRealFourier.const 0
  apply (hα.mul ((hd i).mul (hd j))).add
  have h1 (a : ℝ) (f : Fin 2 → ℝ) : Fin.cases a f 1 = f 0 := rfl
  have h2 (a : ℝ) (f : Fin 2 → ℝ) : Fin.cases a f 2 = f 1 := rfl
  fin_cases i <;> fin_cases j <;>
    simp [stationaryField,horizontalLift,scaleTransverseTensor,lastCoordinateTransverse,
      transversePoint,h1,h2]
  all_goals first | exact FiniteRealFourier.const 0 | apply (FiniteRealFourier.const R).mul; apply hG

/-- Constant transverse matrices give a nonlinear laboratory family
with no further spectral hypothesis. -/
theorem laboratoryShearField_allEnergy_noFlat_constantTransverse (α : Cell → ℝ)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hPos : ∀ x, 0 < α x)
    (ψ : UnitAddCircle → ℝ) (hψ : ContDiff ℝ ∞ (fun t : ℝ => ψ (t : UnitAddCircle)))
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : ∀ i j, C i j = C j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x) :
    ∃ R₀ > 0, ∀ R > R₀, ∀ E : ℝ, ¬ Flat (laboratoryShearField α ψ (fun _ => C) R) E := by
  let β := laboratoryTransportedProfile α ψ
  obtain ⟨R₀,hR₀,h⟩ := closedSlopeField_allEnergy_noFlat_of_smooth_constantTransverse β
    (smooth_laboratoryTransportedProfile α ψ hα hψ) (fun _ => hPos _) C hC ha hell
  refine ⟨R₀,hR₀,fun R hR E hFlat => ?_⟩
  have hzero : TransverseFunction (0 : Cell → ℝ) := fun _ _ _ => rfl
  have hzeroSmooth : ContDiff ℝ ∞ ((0 : Cell → ℝ) ∘ torusProjection) := contDiff_const
  apply h R hR 0 0 hzero hzeroSmooth E
  have hz : closedSlopeField β (scaleTransverseTensor (fun _ => C) R) 0 0 =
      stationaryField β (scaleTransverseTensor (fun _ => C) R) 0 := by
    funext x
    simp [closedSlopeField,realCoordinateDeriv]
    rfl
  rw [hz]
  intro k
  exact (laboratoryShearField_present_iff α ψ hψ (fun _ => C) R k E).mp (hFlat k)

end PeriodicAcoustic.Class37
