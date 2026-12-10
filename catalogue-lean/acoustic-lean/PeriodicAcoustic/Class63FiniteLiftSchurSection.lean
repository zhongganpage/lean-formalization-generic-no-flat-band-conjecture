import PeriodicAcoustic.Class63LiftTrialAssembly
import PeriodicAcoustic.Class63FiniteUniformGain

/-! A fixed positive core comparison and a uniformly positive exterior
trial space give the same gain margin on every finite section. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {X Y H B U V : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def liftSchurUniformGap (δ q : ℝ) : ℝ := δ/(2*(1+q^2))

theorem liftSchurUniformGap_pos {δ : ℝ} (hδ : 0 < δ) (q : ℝ) :
    0 < liftSchurUniformGap δ q := by
  unfold liftSchurUniformGap
  positivity

theorem exists_uniform_positiveLiftSection
    (A : X →L[ℂ] X) (C : Y →L[ℂ] X) (D : Y →L[ℂ] Y) (Q : X →L[ℂ] Y)
    (hD : IsSelfAdjoint D) (hQ : D.comp Q = C.adjoint)
    (J : U →ₗ[ℂ] X) (K : V →ₗ[ℂ] Y) (hJ : Function.Injective J) (hK : Function.Injective K)
    (E : (X × Y) ≃ₗ[ℂ] H × H) (M : H →L[ℂ] H) (L : B →L[ℂ] H) (R : H →L[ℂ] B)
    (δ q : ℝ) (hδ : 0 < δ) (hq : ‖Q‖ ≤ q)
    (hDim : Module.finrank ℂ U + Module.finrank ℂ V = Module.finrank ℂ H)
    (hCore : ∀ u, δ*‖J u‖^2 ≤ (inner ℂ (J u) (A (J u)-C (Q (J u)))).re)
    (hExterior : ∀ v, δ*‖K v‖^2 ≤ (inner ℂ (K v) (D (K v))).re)
    (hNorm : ∀ w, ‖(E w).1‖^2+‖(E w).2‖^2 = ‖w.1‖^2+‖w.2‖^2)
    (hForm : ∀ w, (inner ℂ w.1 (A w.1+C w.2)).re+(inner ℂ w.2 (C.adjoint w.1+D w.2)).re =
      2*(inner ℂ (E w).2 (M (E w).1)).re -
        (1/2 : ℝ)*(‖R (E w).1‖^2+‖L.adjoint (E w).2‖^2)) :
    ∃ P : Submodule ℂ (H × H), Module.finrank ℂ P = Module.finrank ℂ H ∧
      ∀ u : P, liftSchurUniformGap δ q*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
        2*(inner ℂ u.val.2 (M u.val.1)).re -
          (1/2 : ℝ)*(‖R u.val.1‖^2+‖L.adjoint u.val.2‖^2) := by
  let I := E.toLinearMap.comp (liftSchurTrial J K Q)
  have hI : Function.Injective I := E.injective.comp (liftSchurTrial_injective J K Q hJ hK)
  have hdim : Module.finrank ℂ I.range = Module.finrank ℂ H := by
    rw [LinearMap.finrank_range_of_inj hI, Module.finrank_prod]
    exact hDim
  refine ⟨I.range,hdim,?_⟩
  intro x
  obtain ⟨u,hu⟩ := LinearMap.mem_range.mp x.property
  let w := liftSchurTrial J K Q u
  have hx : x.val = E w := hu.symm
  rw [hx]
  rw [← hForm w,hNorm w]
  have hq' := pow_le_pow_left₀ (norm_nonneg Q) hq 2
  have hGap : liftSchurUniformGap δ q ≤ δ/(2*(1+‖Q‖^2)) := by
    apply div_le_div_of_nonneg_left hδ.le (by positivity)
    linarith only [hq']
  exact (mul_le_mul_of_nonneg_right hGap (by positivity)).trans
    (liftSchurTrial_gap A C D Q hD hQ J K δ hδ.le hCore hExterior u)

end PeriodicAcoustic.Class63

