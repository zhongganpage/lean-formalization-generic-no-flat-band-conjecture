import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Smooth left inverses for pointwise injective finite derivative data. -/

noncomputable section

open scoped ContDiff InnerProductSpace
open Set Filter ContinuousLinearMap

namespace PeriodicAcoustic.PassiveJet

/-- A smooth family from finite-dimensional jet data into a Hilbert space
admits a smooth left inverse near a point where it is injective. -/
theorem exists_smooth_leftInverse_near
    {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (T : X → V →L[ℂ] W) (hT : ContDiff ℝ ∞ T) (x₀ : X) (h₀ : Function.Injective (T x₀)) :
    ∃ (U : Set X) (L : X → W →L[ℂ] V), IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ ∞ L U ∧
      ∀ x ∈ U, (L x).comp (T x) = ContinuousLinearMap.id ℂ V := by
  let _ : CompleteSpace V := FiniteDimensional.complete ℂ V
  let S : W →L[ℂ] V := (T x₀).adjoint
  let B : X → V →L[ℂ] V := fun x => S.comp (T x)
  let C := (ContinuousLinearMap.compL ℂ V W V S).restrictScalars ℝ
  have hB : ContDiff ℝ ∞ B := C.contDiff.comp hT
  have hBi : Function.Injective (B x₀) := (T x₀).adjoint_comp_self_injective_iff.mpr h₀
  have hBu : IsUnit (B x₀) := ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hBi, (LinearMap.injective_iff_surjective (f := (B x₀).toLinearMap)).mp hBi⟩
  let U : Set X := B ⁻¹' { b | IsUnit b }
  have hOpen : IsOpen U := Units.isOpen.preimage hB.continuous
  have hMem : x₀ ∈ U := hBu
  let L : X → W →L[ℂ] V := fun x => (Ring.inverse (B x)).comp S
  refine ⟨U, L, hOpen, hMem, ?_, ?_⟩
  · intro x hx
    have hu : IsUnit (B x) := hx
    let D := ((ContinuousLinearMap.compL ℂ W V V).flip S).restrictScalars ℝ
    have hInv : ContDiffAt ℝ ∞ (Ring.inverse : (V →L[ℂ] V) → (V →L[ℂ] V)) (B x) := by
      rw [← hu.unit_spec]
      exact contDiffAt_ringInverse ℝ hu.unit
    exact (D.contDiff.contDiffAt.comp x (hInv.comp x hB.contDiffAt)).contDiffWithinAt
  · intro x hx
    change (Ring.inverse (B x)).comp (S.comp (T x)) = ContinuousLinearMap.id ℂ V
    exact Ring.inverse_mul_cancel (B x) (show IsUnit (B x) from hx)

/-- For a first-jet-dependent right-hand side, the same local map determines
every second jet from the corresponding first jet. -/
theorem exists_smooth_second_jet_reconstruction
    {X V J W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup J] [NormedSpace ℂ J]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (T : X → V →L[ℂ] W) (D : X → J →L[ℂ] W)
    (hT : ContDiff ℝ ∞ T) (hD : ContDiff ℝ ∞ D) (x₀ : X) (h₀ : Function.Injective (T x₀)) :
    ∃ (U : Set X) (L : X → J →L[ℂ] V), IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ ∞ L U ∧
      ∀ x ∈ U, ∀ (first : J) (second : V), T x second = D x first → second = L x first := by
  obtain ⟨U, L, hOpen, hx₀, hL, hLeft⟩ := exists_smooth_leftInverse_near T hT x₀ h₀
  have hF : ContDiff ℂ ∞ (fun p : (W →L[ℂ] V) × (J →L[ℂ] W) => p.1.comp p.2) :=
    isBoundedBilinearMap_comp.contDiff
  refine ⟨U, fun x => (L x).comp (D x), hOpen, hx₀,
    (hF.restrict_scalars ℝ).comp₂_contDiffOn hL hD.contDiffOn, ?_⟩
  intro x hx first second h
  have hI : L x (T x second) = second := congrArg (fun P : V →L[ℂ] V => P second) (hLeft x hx)
  rw [← hI, h]
  rfl

end PeriodicAcoustic.PassiveJet

