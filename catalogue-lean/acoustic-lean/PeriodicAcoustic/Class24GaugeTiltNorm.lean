import PeriodicAcoustic.Class24GaugeTilt
import PeriodicAcoustic.Class21AnalyticTail

/-! A fixed angular width surplus absorbs the polynomial moment of
one tilt derivative in the physical anisotropic Fourier norm. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class24

open Class21

theorem summable_and_analyticNorm_le_of_gaugeTilt
    {X : Type*} [SeminormedAddCommGroup X]
    (A B : Index → X) (a a' : ℝ) (γ γ' K L : Fin 2 → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (ha : a' ≤ a) (hL : ∀ j, 0 ≤ L j)
    (hγ : ∀ j, γ' j+K j+δ ≤ γ j)
    (hA : Summable (fun n => anisotropicAnalyticWeight a γ n*‖A n‖))
    (hB : ∀ n, ‖B n‖ ≤ Real.exp (transverseWeight K n)*transverseWeight L n*‖A n‖) :
    Summable (fun n => anisotropicAnalyticWeight a' γ' n*‖B n‖) ∧
      anisotropicAnalyticNorm a' γ' B ≤ ((∑ j, L j)/δ)*anisotropicAnalyticNorm a γ A := by
  let T := ∑ j, L j
  have hT : 0 ≤ T := Finset.sum_nonneg fun j _ => hL j
  let C := T/δ
  have hC : 0 ≤ C := div_nonneg hT hδ.le
  let K' (j : Fin 2) := K j+δ
  let A' (n : Index) := C*‖A n‖
  let B' (n : Index) := ‖B n‖
  have hAn (n : Index) : ‖A' n‖ = C*‖A n‖ :=
    Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))
  have hBn (n : Index) : ‖B' n‖ = ‖B n‖ := Real.norm_of_nonneg (norm_nonneg _)
  have hApoint (n : Index) :
      anisotropicAnalyticWeight a γ n*‖A' n‖ = C*(anisotropicAnalyticWeight a γ n*‖A n‖) := by
    rw [hAn]
    ring
  have hAs : Summable (fun n => anisotropicAnalyticWeight a γ n*‖A' n‖) := by
    simpa only [hApoint] using hA.mul_left C
  have hΓ (j : Fin 2) : γ' j+K' j ≤ γ j := by simpa only [K',← add_assoc] using hγ j
  have hCoeff (n : Index) : ‖B' n‖ ≤ Real.exp (transverseWeight K' n)*‖A' n‖ := by
    let q := ∑ j : Fin 2, |(n j.succ : ℝ)|
    have hLsum : transverseWeight L n ≤ T*q := by
      rw [transverseWeight,Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ _))
          (abs_nonneg _)
    have hWeight : transverseWeight K' n = transverseWeight K n+δ*q := by
      simp only [transverseWeight,K',add_mul,Finset.sum_add_distrib,Finset.mul_sum,q]
    have hq : δ*q ≤ Real.exp (δ*q) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hPoly : transverseWeight L n ≤ C*Real.exp (δ*q) := by
      refine hLsum.trans ?_
      calc
        _ = C*(δ*q) := by dsimp only [C]; field_simp [hδ.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hq hC
    calc
      ‖B' n‖ ≤ Real.exp (transverseWeight K n)*transverseWeight L n*‖A n‖ := by rw [hBn]; exact hB n
      _ ≤ Real.exp (transverseWeight K n)*(C*Real.exp (δ*q))*‖A n‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoly (Real.exp_nonneg _)) (norm_nonneg _)
      _ = _ := by rw [hAn,hWeight,Real.exp_add]; ring
  obtain ⟨hSum,hBudget⟩ := summable_and_analyticNorm_le_of_gauge A' B' a a' γ γ' K' ha hΓ hAs hCoeff
  refine ⟨by simpa only [hBn] using hSum,?_⟩
  simpa only [anisotropicAnalyticNorm,hBn,hApoint,tsum_mul_left] using hBudget

end PeriodicAcoustic.Class24
