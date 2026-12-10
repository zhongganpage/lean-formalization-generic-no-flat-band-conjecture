import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic

/-! Algebra in the full-cell reflection proof. The domain is the space
of homogeneous solutions on a cylinder. The four maps represent the
two value and two outward conormal traces. -/

noncomputable section

namespace PeriodicAcoustic

variable {S H : Type*} [AddCommGroup S] [Module ℂ S] [AddCommGroup H] [Module ℂ H]

/-- Reflection interchanges both value traces and outward conormal traces. -/
structure ReflectedBoundaryTraces where
  reflect : S →ₗ[ℂ] S
  reflect_twice : Function.Involutive reflect
  leftValue : S →ₗ[ℂ] H
  rightValue : S →ₗ[ℂ] H
  leftFlux : S →ₗ[ℂ] H
  rightFlux : S →ₗ[ℂ] H
  value_reflect : ∀ u, leftValue (reflect u) = rightValue u
  flux_reflect : ∀ u, leftFlux (reflect u) = rightFlux u

namespace ReflectedBoundaryTraces

variable (D : ReflectedBoundaryTraces (S := S) (H := H))

theorem rightValue_reflect (u : S) :
    D.rightValue (D.reflect u) = D.leftValue u := by
  rw [← D.value_reflect, D.reflect_twice u]

theorem rightFlux_reflect (u : S) :
    D.rightFlux (D.reflect u) = D.leftFlux u := by
  rw [← D.flux_reflect, D.reflect_twice u]

/-- Homogeneous Dirichlet solutions. -/
def dirichlet : Submodule ℂ S := D.leftValue.ker ⊓ D.rightValue.ker

theorem mem_dirichlet (u : S) :
    u ∈ D.dirichlet ↔ D.leftValue u = 0 ∧ D.rightValue u = 0 := Iff.rfl

theorem reflect_dirichlet {u : S} (hu : u ∈ D.dirichlet) : D.reflect u ∈ D.dirichlet := by
  obtain ⟨h1,h2⟩ := (D.mem_dirichlet u).mp hu
  exact (D.mem_dirichlet _).mpr ⟨by rw [D.value_reflect, h2], by rw [D.rightValue_reflect, h1]⟩

/-- The finite Dirichlet obstruction in the analytic application. -/
def obstruction : Submodule ℂ H := D.dirichlet.map D.leftFlux

theorem obstruction_eq_right : D.obstruction = D.dirichlet.map D.rightFlux := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨D.reflect u,D.reflect_dirichlet hu,D.rightFlux_reflect u⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨D.reflect u,D.reflect_dirichlet hu,D.flux_reflect u⟩

def matchingFlux (z : ℂ) : S →ₗ[ℂ] H := D.rightFlux + z • D.leftFlux

/-- On Dirichlet solutions the matching conormal correction ranges over
exactly the one-face obstruction, for every multiplier other than ±1. -/
theorem matchingFlux_map_dirichlet (z : ℂ) (hz : z ^ 2 ≠ 1) :
    D.dirichlet.map (D.matchingFlux z) = D.obstruction := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    have h1 : D.rightFlux u ∈ D.obstruction :=
      ⟨D.reflect u,D.reflect_dirichlet hu,D.flux_reflect u⟩
    have h2 : D.leftFlux u ∈ D.obstruction := ⟨u,hu,rfl⟩
    exact D.obstruction.add_mem h1 (D.obstruction.smul_mem z h2)
  · rintro ⟨u,hu,rfl⟩
    let v := (z ^ 2 - 1)⁻¹ • (z • u - D.reflect u)
    refine ⟨v, D.dirichlet.smul_mem _ (D.dirichlet.sub_mem
      (D.dirichlet.smul_mem _ hu) (D.reflect_dirichlet hu)), ?_⟩
    dsimp only [v,matchingFlux,LinearMap.add_apply,LinearMap.smul_apply]
    simp only [map_smul,map_sub,D.flux_reflect,D.rightFlux_reflect]
    have hz' : z ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hz
    calc
      _ = ((z ^ 2 - 1)⁻¹ * (z ^ 2 - 1)) • D.leftFlux u := by
        module
      _ = _ := by rw [inv_mul_cancel₀ hz',one_smul]

/-- The two matching conditions reduce to the projected quadratic boundary
pencil once a one-sided Poisson lift of the boundary value is given. This
covers the resonant case in which Dirichlet solutions are present. -/
theorem reflected_boundary_matching_iff (z : ℂ) (hz : z ^ 2 ≠ 1)
    (p : S) (hzero : D.rightValue p = 0) :
    (∃ u : S, D.leftValue u = D.leftValue p ∧ D.rightValue u = z • D.leftValue p ∧
      D.matchingFlux z u = 0) ↔
    (2 * z) • D.leftFlux p + (1 + z ^ 2) • D.rightFlux p ∈ D.obstruction := by
  let pz := p + z • D.reflect p
  have hl : D.leftValue pz = D.leftValue p := by
    simp [pz,D.value_reflect,hzero]
  have hr : D.rightValue pz = z • D.leftValue p := by
    simp [pz,D.rightValue_reflect,hzero]
  have hb : D.matchingFlux z pz = (2 * z) • D.leftFlux p + (1 + z ^ 2) • D.rightFlux p := by
    simp only [pz,matchingFlux,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
      D.flux_reflect,D.rightFlux_reflect]
    module
  rw [← hb, ← D.matchingFlux_map_dirichlet z hz]
  constructor
  · rintro ⟨u,hu,hu',hf⟩
    refine ⟨pz-u,(D.mem_dirichlet _).mpr ⟨?_,?_⟩,?_⟩
    · rw [map_sub,hl,hu,sub_self]
    · rw [map_sub,hr,hu',sub_self]
    · rw [map_sub,hf,sub_zero]
  · rintro ⟨v,hv,hf⟩
    obtain ⟨hv',hv''⟩ := (D.mem_dirichlet v).mp hv
    refine ⟨pz-v,?_,?_,?_⟩
    · rw [map_sub,hl,hv',sub_zero]
    · rw [map_sub,hr,hv'',sub_zero]
    · rw [map_sub,hf,sub_self]

/-- The off-diagonal conormal trace is injective modulo the obstruction,
given uniqueness from zero value and conormal traces on the right face. -/
theorem eq_zero_of_crossFlux_mem_obstruction
    (hCauchy : ∀ u, D.rightValue u = 0 → D.rightFlux u = 0 → u = 0)
    (p : S) (hp : D.rightValue p = 0) (hf : D.rightFlux p ∈ D.obstruction) : p ∈ D.dirichlet := by
  rw [D.obstruction_eq_right] at hf
  obtain ⟨u,hu,he⟩ := hf
  have h := hCauchy (p-u) (by rw [map_sub,hp,((D.mem_dirichlet u).mp hu).2,sub_zero])
    (by rw [map_sub,he,sub_self])
  exact (sub_eq_zero.mp h).symm ▸ hu

end ReflectedBoundaryTraces
end PeriodicAcoustic
