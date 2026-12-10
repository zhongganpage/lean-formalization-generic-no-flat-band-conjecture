import PeriodicAcoustic.Class70GaugeRealRestriction
import PeriodicAcoustic.Class70StripCompactBounds

/-! Small Fourier coefficients on a prescribed finite set produce a
uniformly small holomorphic principal perturbation on any fixed strip. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

def holomorphicTorusCharacter (n : Index) (z : Fin 3 → ℂ) : ℂ :=
  Complex.exp (∑ j, (n j : ℂ)*(2*Real.pi*Complex.I)*z j)

theorem analyticAt_holomorphicTorusCharacter (n : Index) (z : Fin 3 → ℂ) :
    AnalyticAt ℂ (holomorphicTorusCharacter n) z := by
  unfold holomorphicTorusCharacter
  apply AnalyticAt.cexp'
  apply Finset.analyticAt_fun_sum
  intro j _
  exact analyticAt_const.mul
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).analyticAt z)

theorem holomorphicTorusCharacter_lattice_add (n m : Index) (z : Fin 3 → ℂ) :
    holomorphicTorusCharacter n (z+(fun j => (m j : ℂ))) = holomorphicTorusCharacter n z := by
  have hExp :
      (∑ j, (n j : ℂ)*(2*Real.pi*Complex.I)*(z+(fun j => (m j : ℂ))) j) =
      (∑ j, (n j : ℂ)*(2*Real.pi*Complex.I)*z j)+
        ∑ j, ((n j*m j : ℤ) : ℂ)*(2*Real.pi*Complex.I) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply,Int.cast_mul]
    ring
  unfold holomorphicTorusCharacter
  rw [hExp,Complex.exp_add]
  have h : Complex.exp (∑ j : Fin 3, ((n j*m j : ℤ) : ℂ)*(2*Real.pi*Complex.I)) = 1 := by
    rw [Complex.exp_sum]
    apply Finset.prod_eq_one
    intro j _
    exact Complex.exp_int_mul_two_pi_mul_I (n j*m j)
  rw [h,mul_one]

theorem holomorphicTorusCharacter_agrees_real (n : Index) (x : Phase) :
    holomorphicTorusCharacter n (complexPhasePoint x) = mFourier n (torusProjection x) := by
  simp only [holomorphicTorusCharacter,complexPhasePoint,mFourier,ContinuousMap.coe_mk,torusProjection,
    fourier_coe_apply,Complex.exp_sum,Complex.ofReal_one,div_one]
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  ring

theorem exists_finiteFourier_principalStrip_bound (Λ : Finset Index) (w : Fin 3 → ℝ) :
    ∃ K ≥ 0, ∀ ε : ℝ, 0 ≤ ε → ∀ (c : Fin 3 → Fin 3 → Index → ℂ) (Rreal : Field),
      (∀ i j n, n ∈ Λ → ‖c i j n‖ ≤ ε) →
      (∀ x : Cell, ∀ i j, (Rreal x i j : ℂ) = ∑ n ∈ Λ, c i j n*mFourier n x) →
      ∃ R : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ,
        (∀ i j, AnalyticOnNhd ℂ (fun z => R z i j) univ) ∧
        (∀ z (m : Index), R (z+(fun j => (m j : ℂ))) = R z) ∧
        (∀ x : Phase, ∀ i j, R (complexPhasePoint x) i j = (Rreal (torusProjection x) i j : ℂ)) ∧
        (∀ z ∈ coordinateStrip w, ∀ i j, ‖R z i j‖ ≤ K*ε) := by
  classical
  have hMode (n : Index) : ∃ M > 0, ∀ z : Fin 3 → ℂ, (∀ j, |(z j).im| ≤ w j) →
      ‖holomorphicTorusCharacter n z‖ ≤ M :=
    exists_norm_le_closed_coordinateStrip _ (fun j => w j+1) w (fun j => lt_add_one (w j))
      (fun z _ => (analyticAt_holomorphicTorusCharacter n z).continuousAt.continuousWithinAt)
      (fun z m _ => holomorphicTorusCharacter_lattice_add n m z)
  choose M hM hCap using hMode
  let K := ∑ n ∈ Λ, M n
  have hK : 0 ≤ K := Finset.sum_nonneg fun n _ => (hM n).le
  refine ⟨K,hK,fun ε hε c Rreal hc hReal => ?_⟩
  let R (z : Fin 3 → ℂ) (i j : Fin 3) := ∑ n ∈ Λ, c i j n*holomorphicTorusCharacter n z
  refine ⟨R,fun i j z _ => ?_,fun z m => ?_,fun x i j => ?_,fun z hz i j => ?_⟩
  · exact Finset.analyticAt_fun_sum _ fun n _ => analyticAt_const.mul (analyticAt_holomorphicTorusCharacter n z)
  · funext i j
    simp only [R,holomorphicTorusCharacter_lattice_add]
  · simp only [R,holomorphicTorusCharacter_agrees_real,hReal]
  · unfold R
    refine (norm_sum_le _ _).trans ?_
    have h (n : Index) (hn : n ∈ Λ) : ‖c i j n*holomorphicTorusCharacter n z‖ ≤ M n*ε := by
      rw [norm_mul,mul_comm ‖c i j n‖]
      exact mul_le_mul (hCap n z (fun k => (hz k).le)) (hc i j n hn) (norm_nonneg _) (hM n).le
    simpa only [K,Finset.sum_mul] using Finset.sum_le_sum h

end PeriodicAcoustic.Class70
