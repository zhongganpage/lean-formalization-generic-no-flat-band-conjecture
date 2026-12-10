import PeriodicAcoustic.BalancedPhaseMove
import PeriodicAcoustic.EtaBalancedRayReduction

/-! Persistence of a fixed energy along a balanced displacement forces a stationary eigenstate. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped InnerProductSpace ComplexConjugate Topology

namespace PeriodicAcoustic.Remark158

open Inertia.R159
open private shiftVector shiftVector_val from PeriodicAcoustic.BalancedPhaseMove
open private etaFloor etaFloor_pos fibreResolvent_apply_of_weakEquation from
  PeriodicAcoustic.EtaBalancedRayReduction

private theorem etaBalancedMove_continuous (negative : Bool) (k : Phase) :
    Continuous (etaBalancedMove negative k) := by
  apply continuous_pi
  intro i
  fin_cases i <;> cases negative <;> simp [etaBalancedMove, etaBalancedPhase] <;> fun_prop

private theorem etaBalancedMove_zero (negative : Bool) (k : Phase) :
    etaBalancedMove negative k 0 = k := by
  funext i
  fin_cases i <;> cases negative <;> simp [etaBalancedMove, etaBalancedPhase]

/-- One normalized zero-velocity source can be chosen in the same closed value subspace as
the normalized fixed-energy states at the displaced phases. -/
theorem etaBalanced_stationary_of_persistent_energy (η : ℝ) (hη : |η| < 1)
    (negative : Bool) (k : Phase) {E : ℝ} (hE : 0 ≤ E) (S : Submodule ℂ CellL2)
    (hS : IsClosed (S : Set CellL2))
    (hstates : ∀ (t : ℝ), ∃ u : FormVector (etaBalancedMove negative k t),
      ‖u.val‖ = 1 ∧ u.val ∈ S ∧
        ∀ v, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val) :
    ∃ u : FormVector k, ‖u.val‖ = 1 ∧ u.val ∈ S ∧
      (∀ v, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val) ∧
      inner ℂ u.val (etaBalancedVelocity η negative u) = 0 := by
  classical
  let t (n : ℕ) := 1/((n : ℝ)+1)
  let l (n : ℕ) := etaBalancedMove negative k (t n)
  choose U hUn hUS hUE using fun n : ℕ => hstates (t n)
  let X (n : ℕ) : CellL2 := (U n).val
  let R := fibreResolvent (etaField η) (etaField_bounded η) (etaFloor η)
    (etaFloor_pos hη) (etaField_elliptic η)
  let e : ℂ := (E : ℂ)+1
  have he : e ≠ 0 := by dsimp [e]; exact_mod_cast (show E + 1 ≠ 0 by linarith only [hE])
  have hRn (n : ℕ) : R (l n) (X n) = e⁻¹ • X n :=
    fibreResolvent_apply_of_weakEquation _ _ _ _ _ _ E he (U n) (hUE n)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto l atTop (𝓝 k) := by
    simpa only [l, Function.comp_def, etaBalancedMove_zero] using
      ((etaBalancedMove_continuous negative k).tendsto 0).comp ht
  have hR := continuous_fibreResolvent (etaField η) (etaField_bounded η) (etaFloor η)
    (etaFloor_pos hη) (etaField_elliptic η)
  have hcompact : IsCompactOperator (R k) := isCompactOperator_fibreResolvent _ _ _ _ _ _
  obtain ⟨y₀, _, σ, hσ, hR₀⟩ := (hcompact.isCompact_closure_image_closedBall 1).tendsto_subseq
    (fun n => subset_closure ⟨X n, by simp [Metric.mem_closedBall, dist_zero_right, X, hUn n], rfl⟩)
  have hRsub : Tendsto (fun n => R (l (σ n))) atTop (𝓝 (R k)) :=
    ((hR.tendsto k).comp hl).comp hσ.tendsto_atTop
  have hsmall : Tendsto (fun n => R (l (σ n)) (X (σ n)) - R k (X (σ n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hNorm := (hRsub.sub (tendsto_const_nhds (x := R k))).norm
    simp only [sub_self, norm_zero] at hNorm
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hNorm
    change ‖(R (l (σ n)) - R k) (X (σ n))‖ ≤ _
    have hh := (R (l (σ n)) - R k).le_opNorm (X (σ n))
    simpa only [X, hUn, mul_one] using hh
  have hRlim : Tendsto (fun n => R (l (σ n)) (X (σ n))) atTop (𝓝 y₀) := by
    change Tendsto (fun n => R k (X (σ n))) atTop (𝓝 y₀) at hR₀
    simpa only [sub_add_cancel, zero_add] using hsmall.add hR₀
  let y : CellL2 := e • y₀
  have hX : Tendsto (fun n => X (σ n)) atTop (𝓝 y) := by
    simpa only [hRn, smul_inv_smul₀ he, y] using hRlim.const_smul e
  have hyn : ‖y‖ = 1 := tendsto_nhds_unique hX.norm (by
    simpa only [X, hUn] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have hyS : y ∈ S := hS.mem_of_tendsto hX (Eventually.of_forall fun n => hUS (σ n))
  have hy : R k y = e⁻¹ • y := by
    calc
      _ = y₀ := tendsto_nhds_unique ((R k).continuous.tendsto y |>.comp hX) hR₀
      _ = _ := (inv_smul_smul₀ he y₀).symm
  obtain ⟨u, hu, hweak⟩ := fibreResolvent_weak_equation (etaField η) (etaField_bounded η)
    (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) k (e • y)
  change u.val = R k (e • y) at hu
  rw [map_smul, hy, smul_inv_smul₀ he] at hu
  have heq (v : FormVector k) : weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val := by
    have hh := hweak v
    have hsm : inner ℂ v.val (e • y) = e * inner ℂ v.val y := inner_smul_right v.val y e
    rw [hu, hsm] at hh
    rw [hu]
    dsimp [e] at hh
    linear_combination hh
  refine ⟨u, hu ▸ hyn, hu ▸ hyS, heq, ?_⟩
  have hId (n : ℕ) : inner ℂ (X (σ n)) (etaBalancedVelocity η negative u) =
      -(2 * (t (σ n) : ℂ)) * inner ℂ (X (σ n)) u.val := by
    let w : FormVector k := shiftVector (U (σ n))
    have hw : w.val = X (σ n) := shiftVector_val _
    have hW : (shiftVector (l := l (σ n)) w) = U (σ n) := FormVector.val_injective _
      ((shiftVector_val w).trans hw)
    have hform := etaBalancedMove_weakForm η negative (t (σ n)) w u
    have htest : weakForm (etaField η) (U (σ n)) (shiftVector (l := l (σ n)) u) =
        (E : ℂ) * inner ℂ (X (σ n)) u.val := by
      have hh := congrArg (starRingEnd ℂ) (hUE (σ n) (shiftVector (l := l (σ n)) u))
      have hconj : conj (weakForm (etaField η) (shiftVector (l := l (σ n)) u) (U (σ n))) =
          weakForm (etaField η) (U (σ n)) (shiftVector (l := l (σ n)) u) :=
        Inertia.weakForm_conjugate (etaField_symmetric η) _ _
      rw [hconj] at hh
      simpa only [map_mul, Complex.conj_ofReal, inner_conj_symm, shiftVector_val, X] using hh
    change weakForm (etaField η) (shiftVector (l := l (σ n)) w) (shiftVector (l := l (σ n)) u) = _ at hform
    rw [hW, htest, heq, hw] at hform
    have hfac : (t (σ n) : ℂ) * (inner ℂ (X (σ n)) (etaBalancedVelocity η negative u) +
        (2 * (t (σ n) : ℂ)) * inner ℂ (X (σ n)) u.val) = 0 := by linear_combination -hform
    have htn : (t (σ n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [t]; positivity)
    linear_combination (mul_eq_zero.mp hfac).resolve_left htn
  have hleft : Tendsto (fun n => inner ℂ (X (σ n)) (etaBalancedVelocity η negative u)) atTop
      (𝓝 (inner ℂ y (etaBalancedVelocity η negative u))) :=
    hX.inner (tendsto_const_nhds (x := etaBalancedVelocity η negative u))
  have htσ : Tendsto (fun n => ((t (σ n) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (ht.comp hσ.tendsto_atTop)
  have hinner : Tendsto (fun n => inner ℂ (X (σ n)) u.val) atTop (𝓝 (inner ℂ y u.val)) :=
    hX.inner (tendsto_const_nhds (x := u.val))
  have hright := ((htσ.const_mul (2 : ℂ)).neg.mul hinner)
  have hlim : Tendsto (fun n => inner ℂ (X (σ n)) (etaBalancedVelocity η negative u)) atTop (𝓝 0) := by
    simpa only [← hId, Complex.ofReal_zero, mul_zero, neg_zero, zero_mul] using hright
  simpa only [hu] using tendsto_nhds_unique hleft hlim

end PeriodicAcoustic.Remark158

