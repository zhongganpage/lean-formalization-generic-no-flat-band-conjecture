import PeriodicAcoustic.R053WeakDistributionPairing
import PeriodicAcoustic.R053DirectionalProduct

/-! The expanded weak pairing equals the pencil with both derivatives on
the test function, without differentiating the unknown L² state. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Remark053

attribute [local instance] circleHaarMeasureSpace

variable {d : Type*} [Fintype d]

theorem inner_real_multiplier_left (B : BoundedTorusMultiplier d)
    (hB : ∀ᵐ x ∂torusMeasure d, conj (B.value x) = B.value x)
    (v u : TorusL2 d) :
    inner ℂ (B.prodL2 v) u = inner ℂ v (B.prodL2 u) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [B.prodL2_ae v,B.prodL2_ae u,hB] with x hv hu hb
  simp only [RCLike.inner_apply',hv,hu,map_mul,hb]
  ring

/-- On a second-order test function the first adjoint factor and its
product by B lie in the weak directional first-order graph. -/
theorem adjointDirectionMultiplier_graph (ω : d → ℝ) (q : ℂ)
    (B DB : BoundedTorusMultiplier d) (hB : InDirectionalGraph ω B.l2 DB.l2)
    (φ dφ ddφ : TorusL2 d) (h : InDirectionalGraph ω φ dφ)
    (h' : InDirectionalGraph ω dφ ddφ) :
    InDirectionalGraph ω (B.prodL2 (adjointDirection q φ dφ))
      (B.prodL2 (adjointDirection q dφ ddφ) + DB.prodL2 (adjointDirection q φ dφ)) :=
  directionalGraph_mul ω B DB hB
    (directionalGraph_sub ω (directionalGraph_smul ω (conj q) h) h')

/-- The unexpanded distributional pencil Q B Q − V, in the periodic
gauge. Both adjoint factors are placed on the second-order test value. -/
def unexpandedDirectionalDistributionPairing (p τ : ℝ)
    (B DB V : BoundedTorusMultiplier d) (u φ dφ ddφ : TorusL2 d) : ℂ :=
  let q := shiftConstant p τ
  let ψ := adjointDirection q φ dφ
  let dψ := adjointDirection q dφ ddφ
  inner ℂ (adjointDirection q (B.prodL2 ψ) (B.prodL2 dψ + DB.prodL2 ψ)) u -
    inner ℂ φ (V.prodL2 u)

theorem unexpandedDirectionalDistributionPairing_eq (p τ : ℝ)
    (B DB V : BoundedTorusMultiplier d)
    (hB : ∀ᵐ x ∂torusMeasure d, conj (B.value x) = B.value x)
    (hDB : ∀ᵐ x ∂torusMeasure d, conj (DB.value x) = DB.value x)
    (u φ dφ ddφ : TorusL2 d) :
    unexpandedDirectionalDistributionPairing p τ B DB V u φ dφ ddφ =
      directionalDistributionPairing p τ B DB V u φ dφ ddφ := by
  let q := shiftConstant p τ
  let ψ := adjointDirection q φ dφ
  let dψ := adjointDirection q dφ ddφ
  have hq : adjointDirection q ψ dψ = adjointDirectionSquared q φ dφ ddφ := by
    dsimp only [ψ,dψ,adjointDirection,adjointDirectionSquared]
    rw [smul_sub,smul_smul,pow_two,two_mul,add_smul]
    abel
  have hOuter : adjointDirection q (B.prodL2 ψ) (B.prodL2 dψ + DB.prodL2 ψ) =
      B.prodL2 (adjointDirectionSquared q φ dφ ddφ) - DB.prodL2 ψ := by
    rw [← hq]
    change conj q • B.mulCLM ψ - (B.mulCLM dψ + DB.prodL2 ψ) =
      B.mulCLM (conj q • ψ - dψ) - DB.prodL2 ψ
    rw [map_sub,map_smul]
    abel
  change inner ℂ (adjointDirection q (B.prodL2 ψ) (B.prodL2 dψ+DB.prodL2 ψ)) u -
      inner ℂ φ (V.prodL2 u) =
    inner ℂ (adjointDirectionSquared q φ dφ ddφ) (B.prodL2 u) -
      inner ℂ ψ (DB.prodL2 u) - inner ℂ φ (V.prodL2 u)
  rw [hOuter,inner_sub_left,inner_real_multiplier_left B hB,inner_real_multiplier_left DB hDB]

/-- Fourier testing is equivalent to placing Q* B Q* on every second-order
test value, with real B and DB; no graph premise is imposed on the unknown. -/
theorem distributionalDirectionalEquation_iff_unexpanded_weak_tests
    (ω : d → ℝ) (p τ : ℝ) (B DB V : BoundedTorusMultiplier d)
    (hB : ∀ᵐ x ∂torusMeasure d, conj (B.value x) = B.value x)
    (hDB : ∀ᵐ x ∂torusMeasure d, conj (DB.value x) = DB.value x) (u : TorusL2 d) :
    DistributionalDirectionalEquation ω p τ B DB V u ↔
      ∀ φ dφ ddφ : TorusL2 d,
        InDirectionalGraph ω φ dφ → InDirectionalGraph ω dφ ddφ →
        unexpandedDirectionalDistributionPairing p τ B DB V u φ dφ ddφ = 0 := by
  simp_rw [unexpandedDirectionalDistributionPairing_eq p τ B DB V hB hDB]
  exact distributionalDirectionalEquation_iff_weak_tests ω p τ B DB V u


end PeriodicAcoustic.Remark053
