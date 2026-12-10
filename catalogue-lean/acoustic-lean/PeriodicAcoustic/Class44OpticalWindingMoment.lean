import PeriodicAcoustic.Class44CartesianWindingDerivatives
import PeriodicAcoustic.Class44FirstTransverseOptical

/-! Fixed optical Fourier modes of the Cartesian winding family
converge uniformly with all fixed slow axial and vertical derivatives. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class44

open Class41

attribute [local instance] circleHaarMeasureSpace

/-- A fixed first-coordinate Fourier coefficient of the wound axial entry
in the optical transverse chart. The first and last slow parameters
are held fixed when integrating in the optical coordinate. -/
def firstOpticalWindingMoment {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (f : UnitAddTorus (Fin 4) → ℝ) (h : ℤ) (N : ℕ) (x : Cell) : ℂ :=
  ∫ X : UnitAddCircle,
    let u := firstOpticalInversePoint C X
    fourier (-h) X*(f (fastCirclePoint ![x 0,u,x 2] (N • u)) : ℂ)

/-- Class 44's fixed-mode convergence applies to a literal fast
Cartesian winding. Each mixed derivative order uses the same fixed
optical weight as the original mode. -/
theorem tendstoUniformly_firstOpticalWindingMoment_derivatives {J : ℝ → ℝ}
    (C : AxialOpticalChart J) (hJ : Function.Periodic J 1) (hJc : Continuous J)
    (hpos : ∀ t, 0 < J t)
    {f : UnitAddTorus (Fin 4) → ℝ} (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, f (fastCirclePoint x u)) = 0)
    (h : ℤ) (m n : ℕ) :
    TendstoUniformly (fun N x => ((coordinateDeriv 0)^[m] ((coordinateDeriv 2)^[n]
      (firstOpticalWindingMoment C f h N))) x) 0 atTop := by
  let w := firstOpticalWeight C hJ h
  have hw : Continuous w := firstOpticalWeight_continuous C hJ hJc h
  have hMoment (N : ℕ) :
      firstOpticalWindingMoment C f h N = cartesianWindingMoment w f N := by
    funext x
    let ρ (y : Cell) := f (fastCirclePoint y (N • y 1))
    have hρ : Continuous ρ := Complex.continuous_re.comp (fastWinding_smooth hf N).continuous
    exact firstOpticalFourierMoment_eq C hJ hJc hpos ρ hρ (x 0) (x 2) h
  simp_rw [hMoment]
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [eventually_uniform_cartesianWindingMoment_derivatives_lt w hw hf hMean m n hε]
    with N hN
  intro x
  simpa only [Pi.zero_apply,dist_zero_left] using
    hN ⟨m,Nat.lt_succ_self m⟩ ⟨n,Nat.lt_succ_self n⟩ x


/-- The optical chart preserves common bounds for the mixed slow
derivatives of the literal Cartesian winding. -/
theorem exists_uniform_firstOpticalTransport_cartesianWinding_slowDerivativeBound
    {J : ℝ → ℝ} (C : AxialOpticalChart J)
    {f : UnitAddTorus (Fin 4) → ℝ} (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection))
    (k l : ℕ) :
    ∃ B ≥ 0, ∀ (m : Fin (k+1)) (n : Fin (l+1)) (N : ℕ) (x : Cell),
      |((realCoordinateDeriv 0)^[m.val] ((realCoordinateDeriv 2)^[n.val]
        (firstOpticalTransport C (fun y : Cell => f (fastCirclePoint y (N • y 1)))))) x| ≤ B := by
  obtain ⟨B,hB,hBound⟩ := exists_uniform_cartesianWinding_slowDerivativeBound hf k l
  refine ⟨B,hB,fun m n N x => ?_⟩
  rw [realCoordinateDeriv_iterate_firstOpticalTransport C _ 2 (by decide) n.val,
    realCoordinateDeriv_iterate_firstOpticalTransport C _ 0 (by decide) m.val]
  exact hBound m n N ![x 0,firstOpticalInversePoint C (x 1),x 2]
end PeriodicAcoustic.Class44
