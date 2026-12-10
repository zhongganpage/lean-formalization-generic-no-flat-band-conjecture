import PeriodicAcoustic.Class63FiniteLiftLower
import PeriodicAcoustic.Class63LiftSchurPositiveSpace

/-! Positive core and exterior trial vectors lift injectively
through the Schur coordinate change. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {X Y U V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

def liftSchurTrial (J : U →ₗ[ℂ] X) (K : V →ₗ[ℂ] Y) (Q : X →L[ℂ] Y) :
    (U × V) →ₗ[ℂ] (X × Y) :=
  let F := J.comp (LinearMap.fst ℂ U V)
  F.prod (K.comp (LinearMap.snd ℂ U V)-Q.toLinearMap.comp F)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem liftSchurTrial_apply (J : U →ₗ[ℂ] X) (K : V →ₗ[ℂ] Y) (Q : X →L[ℂ] Y) (u : U × V) :
    liftSchurTrial J K Q u = (J u.1,K u.2-Q (J u.1)) := rfl

omit [CompleteSpace X] [CompleteSpace Y] in
theorem liftSchurTrial_injective (J : U →ₗ[ℂ] X) (K : V →ₗ[ℂ] Y) (Q : X →L[ℂ] Y)
    (hJ : Function.Injective J) (hK : Function.Injective K) :
    Function.Injective (liftSchurTrial J K Q) := by
  intro u v huv
  have hf : J u.1 = J v.1 := congrArg Prod.fst huv
  have hg : K u.2-Q (J u.1) = K v.2-Q (J v.1) := congrArg Prod.snd huv
  rw [hf,sub_left_inj] at hg
  exact Prod.ext (hJ hf) (hK hg)

/-- The two trial subspaces keep their dimensions through elimination
and inherit a gap depending only on the two input gaps and ‖Q‖. -/
theorem liftSchurTrial_gap
    (A : X →L[ℂ] X) (C : Y →L[ℂ] X) (D : Y →L[ℂ] Y) (Q : X →L[ℂ] Y)
    (hD : IsSelfAdjoint D) (hQ : D.comp Q = C.adjoint)
    (J : U →ₗ[ℂ] X) (K : V →ₗ[ℂ] Y) (δ : ℝ) (hδ : 0 ≤ δ)
    (hCore : ∀ u, δ*‖J u‖^2 ≤ (inner ℂ (J u) (A (J u)-C (Q (J u)))).re)
    (hExterior : ∀ v, δ*‖K v‖^2 ≤ (inner ℂ (K v) (D (K v))).re)
    (u : U × V) :
    let w := liftSchurTrial J K Q u
    (δ/(2*(1+‖Q‖^2)))*(‖w.1‖^2+‖w.2‖^2) ≤
      (inner ℂ w.1 (A w.1+C w.2)).re+(inner ℂ w.2 (C.adjoint w.1+D w.2)).re := by
  exact liftSchur_transformed_positive_gap A C D Q hD hQ δ hδ (J u.1) (K u.2)
    (hCore u.1) (hExterior u.2)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem norm_lower_of_positiveLiftTrialMap [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    [FiniteDimensional ℂ U] (M : X →L[ℂ] Y) (J : U →ₗ[ℂ] (X × Y))
    (hJ : Function.Injective J) (δ : ℝ) (hδ : 0 < δ)
    (hDim : Module.finrank ℂ U = Module.finrank ℂ X)
    (hPositive : ∀ u, δ*(‖(J u).1‖^2+‖(J u).2‖^2) ≤
      2*(inner ℂ (J u).2 (M (J u).1)).re) (x : X) :
    δ*‖x‖ ≤ ‖M x‖ := by
  apply norm_lower_of_positiveLiftSubspace M J.range δ hδ
    ((LinearMap.finrank_range_of_inj hJ).trans hDim)
  rintro ⟨p,⟨u,rfl⟩⟩
  exact hPositive u

end PeriodicAcoustic.Class63
