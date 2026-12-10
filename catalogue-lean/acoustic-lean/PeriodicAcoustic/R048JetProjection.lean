import PeriodicAcoustic.R048JetPatch
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Smooth projections onto a complement of the constant-rank second coefficient. -/

noncomputable section

open scoped ContDiff InnerProductSpace
open Set ContinuousLinearMap

namespace PeriodicAcoustic.PassiveJet

/-- Constant rank gives a smooth local projection whose kernel is the range
of the possibly singular second-order coefficient. -/
theorem exists_smooth_range_kernel_projection
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : X → V →L[ℂ] V) (hT : ContDiff ℝ ∞ T) (x₀ : X)
    (S : Set X) (hS : IsOpen S) (hx₀ : x₀ ∈ S)
    (hRank : ∀ x ∈ S, Module.finrank ℂ (LinearMap.range (T x).toLinearMap) =
      Module.finrank ℂ (LinearMap.range (T x₀).toLinearMap)) :
    ∃ (U : Set X) (J : X → V →L[ℂ] V), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ S ∧ ContDiffOn ℝ ∞ J U ∧
      ∀ x ∈ U, (J x).comp (J x) = J x ∧ (J x).ker = LinearMap.range (T x).toLinearMap := by
  let _ : CompleteSpace V := FiniteDimensional.complete ℂ V
  let K := (T x₀).ker
  let R : X → Kᗮ →L[ℂ] V := fun x => (T x).comp Kᗮ.subtypeL
  let C := ((ContinuousLinearMap.compL ℂ Kᗮ V V).flip Kᗮ.subtypeL).restrictScalars ℝ
  have hR : ContDiff ℝ ∞ R := C.contDiff.comp hT
  have hR0 : Function.Injective (R x₀) := by
    intro a b he
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hK : (a : V) - (b : V) ∈ K := by
      change T x₀ ((a : V) - (b : V)) = 0
      exact (map_sub (T x₀) _ _).trans (sub_eq_zero.mpr he)
    have hK' : (a : V) - (b : V) ∈ Kᗮ := (Kᗮ).sub_mem a.property b.property
    have hBoth : (a : V) - (b : V) ∈ K ⊓ Kᗮ := ⟨hK, hK'⟩
    rwa [K.inf_orthogonal_eq_bot, Submodule.mem_bot] at hBoth
  obtain ⟨U, L, hU, hxU, hL, hLeft⟩ := exists_smooth_leftInverse_near R hR x₀ hR0
  have hLe (x : X) : LinearMap.range (R x).toLinearMap ≤ LinearMap.range (T x).toLinearMap := by
    rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  have hRge : LinearMap.range (T x₀).toLinearMap ≤ LinearMap.range (R x₀).toLinearMap := by
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ K ⊔ Kᗮ := by rw [K.isCompl_orthogonal.sup_eq_top]; trivial
    obtain ⟨w, hw, z, hz, hv'⟩ := Submodule.mem_sup.mp hv
    refine ⟨⟨z, hz⟩, ?_⟩
    change T x₀ z = T x₀ v
    rw [← hv', map_add, show T x₀ w = 0 from hw, zero_add]
  have hSame (x : X) (hx : x ∈ U ∩ S) :
      LinearMap.range (R x).toLinearMap = LinearMap.range (T x).toLinearMap := by
    have hInj : Function.Injective (R x) := by
      apply Function.LeftInverse.injective (g := L x)
      intro v
      exact congrArg (fun B : Kᗮ →L[ℂ] Kᗮ => B v) (hLeft x hx.1)
    apply Submodule.eq_of_le_of_finrank_le (hLe x)
    rw [hRank x hx.2, ← le_antisymm (hLe x₀) hRge,
      LinearMap.finrank_range_of_inj (f := (R x₀).toLinearMap) hR0,
      LinearMap.finrank_range_of_inj (f := (R x).toLinearMap) hInj]
  let J : X → V →L[ℂ] V := fun x => ContinuousLinearMap.id ℂ V - (R x).comp (L x)
  refine ⟨U ∩ S, J, hU.inter hS, ⟨hxU, hx₀⟩, inter_subset_right, ?_, ?_⟩
  · have hF : ContDiff ℂ ∞ (fun p : (Kᗮ →L[ℂ] V) × (V →L[ℂ] Kᗮ) => p.1.comp p.2) :=
      isBoundedBilinearMap_comp.contDiff
    exact contDiffOn_const.sub
      ((hF.restrict_scalars ℝ).comp₂_contDiffOn hR.contDiffOn (hL.mono inter_subset_left))
  · intro x hx
    have hFix (v : Kᗮ) : (L x) (R x v) = v := congrArg (fun B : Kᗮ →L[ℂ] Kᗮ => B v) (hLeft x hx.1)
    have hKill (v : Kᗮ) : J x (R x v) = 0 := by
      change R x v - R x (L x (R x v)) = 0
      rw [hFix, sub_self]
    refine ⟨?_, ?_⟩
    · ext v
      change J x (v - R x (L x v)) = J x v
      rw [map_sub, hKill, sub_zero]
    · rw [← hSame x hx]
      ext v
      constructor
      · intro hv
        refine ⟨L x v, ?_⟩
        change v - R x (L x v) = 0 at hv
        exact (sub_eq_zero.mp hv).symm
      · rintro ⟨w, rfl⟩
        exact hKill w

end PeriodicAcoustic.PassiveJet

