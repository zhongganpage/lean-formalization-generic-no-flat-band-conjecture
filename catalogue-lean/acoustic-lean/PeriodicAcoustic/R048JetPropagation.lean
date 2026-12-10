import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A closed first-order system propagates the value of the finite jet. -/

open Set ContinuousLinearMap

namespace PeriodicAcoustic.PassiveJet

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The finite jet follows a homogeneous linear ordinary differential equation
along each straight path in the patch. Grönwall propagates a zero initial jet. -/
theorem jet_zero_on_convex_patch
    (U : Set X) (hU : Convex ℝ U) (x₀ : X) (hx₀ : x₀ ∈ U)
    (A : X → X →L[ℝ] V →L[ℝ] V) (K : ℝ) (hA : ∀ x ∈ U, ‖A x‖ ≤ K)
    (u : X → V) (du : X → X →L[ℝ] V)
    (hd : ∀ x ∈ U, HasFDerivAt u (du x) x)
    (hSystem : ∀ x ∈ U, ∀ v, du x v = A x v (u x)) (h₀ : u x₀ = 0) :
    ∀ y ∈ U, u y = 0 := by
  intro y hy
  let path : ℝ → X := AffineMap.lineMap x₀ y
  have hPath : Continuous path := by fun_prop
  have hMaps : MapsTo path (Icc 0 1) U := hU.mapsTo_lineMap hx₀ hy
  let f := u ∘ path
  let f' (t : ℝ) := du (path t) (y - x₀)
  have hu : ContinuousOn u U := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hf : ContinuousOn f (Icc 0 1) := hu.comp hPath.continuousOn hMaps
  have hDer (t : ℝ) (ht : t ∈ Ico 0 1) : HasDerivWithinAt f (f' t) (Ici t) t := by
    have hm := hMaps (show t ∈ Icc 0 1 from ⟨ht.1, ht.2.le⟩)
    exact ((hd (path t) hm).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap).hasDerivWithinAt
  have hBound (t : ℝ) (ht : t ∈ Ico 0 1) : ‖f' t‖ ≤ (K * ‖y - x₀‖) * ‖f t‖ := by
    have ht' : t ∈ Icc 0 1 := ⟨ht.1, ht.2.le⟩
    have hk := hA (path t) (hMaps ht')
    rw [show f' t = A (path t) (y - x₀) (f t) from hSystem _ (hMaps ht') _]
    exact ((A (path t) (y - x₀)).le_opNorm (f t)).trans
      (mul_le_mul_of_nonneg_right
        (((A (path t)).le_opNorm (y - x₀)).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _)))
        (norm_nonneg _))
  have hStart : f 0 = 0 := by simpa [f, path] using h₀
  have hEnd := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf hDer hStart hBound
    1 (by simp : (1 : ℝ) ∈ Icc 0 1)
  simpa [f, path] using hEnd

/-- Local jet propagation and scalar unique continuation from an open patch
imply the dimension bound. The unique-continuation input acts on data zero
throughout the patch. Point-evaluation injectivity is derived here. -/
theorem finrank_le_of_closed_jet_system
    {S : Type*} [AddCommGroup S] [Module ℂ S] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (U : Set X) (hU : Convex ℝ U) (x₀ : X) (hx₀ : x₀ ∈ U)
    (A : X → X →L[ℝ] V →L[ℝ] V) (K : ℝ) (hA : ∀ x ∈ U, ‖A x‖ ≤ K)
    (jet : S →ₗ[ℂ] (X → V)) (djet : S → X → X →L[ℝ] V)
    (hd : ∀ s x, x ∈ U → HasFDerivAt (jet s) (djet s x) x)
    (hSystem : ∀ s x, x ∈ U → ∀ v, djet s x v = A x v (jet s x))
    (hUC : ∀ s, (∀ x ∈ U, jet s x = 0) → s = 0) :
    Module.finrank ℂ S ≤ Module.finrank ℂ V := by
  let eval : S →ₗ[ℂ] V :=
    { toFun := fun s => jet s x₀
      map_add' := fun s t => congrFun (map_add jet s t) x₀
      map_smul' := fun c s => congrFun (map_smul jet c s) x₀ }
  apply LinearMap.finrank_le_finrank_of_injective (f := eval)
  intro s t he
  apply sub_eq_zero.mp
  refine hUC (s - t) (jet_zero_on_convex_patch U hU x₀ hx₀ A K hA _ _ (hd _) (hSystem _) ?_)
  rw [map_sub, Pi.sub_apply]
  exact sub_eq_zero.mpr he

end PeriodicAcoustic.PassiveJet

