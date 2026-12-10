import PeriodicAcoustic.Class39ShellMatrixPhysical
import PeriodicAcoustic.Class39ShellMultiplicity

/-! The finite Fourier matrix and the averaged shell multiplicity count
the same ordered source and target labels. -/

noncomputable section

open Set
open scoped BigOperators Classical ENNReal

namespace PeriodicAcoustic.Class39

open Class37 Class38 Class43

set_option maxHeartbeats 1200000 in
/-- Reindex the exact finite shell pair sum by displacement and source
label. Both descriptions count repeated displacements with multiplicity. -/
theorem ofReal_shellPair_sum_eq_shellCoefficientMass
    (C : Matrix (Fin 2) (Fin 2) ℝ) (p E L : ℝ) (b : TransversePhase)
    (S : Finset TransverseIndex) (c : TransverseIndex → ℝ) (hc : ∀ q, 0 ≤ c q)
    (hS : ∀ n, n ∈ S ↔ n ∈ freeTransverseShell C p E L b) :
    ENNReal.ofReal (∑ n ∈ S, ∑ m ∈ S, c (n-m)) = shellCoefficientMass C p E L c b := by
  let F (x : TransverseIndex × TransverseIndex) : ℝ≥0∞ :=
    if x.1 ∈ S ∧ x.2 ∈ S then ENNReal.ofReal (c (x.1-x.2)) else 0
  let e : (TransverseIndex × TransverseIndex) ≃ (TransverseIndex × TransverseIndex) :=
    { toFun := fun (q,m) => (m+q,m)
      invFun := fun (n,m) => (n-m,m)
      left_inv := fun (q,m) => by simp [add_comm m q]
      right_inv := fun (n,m) => by simp [add_comm m (n-m)] }
  have hfinite : (∑' x : TransverseIndex × TransverseIndex, F x) =
      ∑ n ∈ S, ∑ m ∈ S, ENNReal.ofReal (c (n-m)) := by
    rw [tsum_eq_sum (s := S ×ˢ S)]
    · rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro m hm
      simp only [F,hn,hm,and_self,ite_true]
    · intro x hx
      change (if x.1 ∈ S ∧ x.2 ∈ S then ENNReal.ofReal (c (x.1-x.2)) else 0) = 0
      exact ite_eq_right (fun hp => hx (Finset.mem_product.mpr hp))
  have hRealSum : ENNReal.ofReal (∑ n ∈ S, ∑ m ∈ S, c (n-m)) =
      ∑ n ∈ S, ∑ m ∈ S, ENNReal.ofReal (c (n-m)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hc _)]
    exact Finset.sum_congr rfl (fun _ _ => ENNReal.ofReal_sum_of_nonneg fun _ _ => hc _)
  rw [hRealSum]
  rw [← hfinite,← e.tsum_eq F,ENNReal.tsum_prod']
  unfold shellCoefficientMass
  apply tsum_congr
  intro q
  apply tsum_congr
  intro m
  have hEq : m+q-m = q := by abel
  change (if m+q ∈ S ∧ m ∈ S then ENNReal.ofReal (c (m+q-m)) else 0) =
    (freeShellPairPhases C p E L q m).indicator (fun _ => ENNReal.ofReal (c q)) b
  rw [hEq,Set.indicator]
  have hp : m+q ∈ S ∧ m ∈ S ↔ b ∈ freeShellPairPhases C p E L q m := by
    change (_ ∧ _) ↔ m ∈ freeTransverseShell C p E L b ∧ m+q ∈ freeTransverseShell C p E L b
    exact ⟨fun h => ⟨(hS m).mp h.2,(hS (m+q)).mp h.1⟩,
      fun h => ⟨(hS (m+q)).mpr h.2,(hS m).mpr h.1⟩⟩
  by_cases h : m+q ∈ S ∧ m ∈ S
  · rw [ite_eq_left h,ite_eq_left (hp.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun hh => h (hp.mpr hh))]

/-- Physical operator-norm compression bound in the same variables as
the phase-averaged pair-count estimate. -/
theorem constantZeroSlope_omittedShellMatrix_le_shellCoefficientMass
    (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ) (b : TransversePhase)
    (N : ℕ) (rows : Finset ℤ) (S : Finset TransverseIndex) (z : ℂ)
    (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (hS : ∀ n, n ∈ S ↔ n ∈ freeTransverseShell G (2*Real.pi) E L b) :
    let χ := constantFiniteHopShellProjection G E L b 0 rows
    let K := finiteOmittedAxialMatrix N rows
      (class39OmittedBlocks z (axialProfileMultiplier d hd) (axialProfileMultiplier U hU))
    ENNReal.ofReal (‖χ.comp (K.comp χ)‖^2) ≤
      shellCoefficientMass G (2*Real.pi) E L (shellMatrixCoefficientMass rows
        (omittedShellMatrixCoeff N z d U)) b := by
  dsimp only
  rw [← ofReal_shellPair_sum_eq_shellCoefficientMass _ _ _ _ _ S _
    (shellMatrixCoefficientMass_nonneg _ _) hS]
  exact ENNReal.ofReal_le_ofReal
    (constantZeroSlope_omittedShellMatrix_opNorm_sq_le G E L b N rows S z d U hd hU hS)

end PeriodicAcoustic.Class39
