import PeriodicAcoustic.Class60StationaryCentralShell

/-! An L² residual growing linearly in the height gives an off-shell
mass bound that is uniform in that height. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class66

attribute [local instance] circleHaarMeasureSpace

/-- The same division is valid on any set of tested rows. -/
theorem central_offShell_mass_le_of_residual
    (P : Index → Prop) [DecidablePred P] (d : Index → ℝ) (f g : CellL2)
    (L s K : ℝ) (hL : 0 < L) (hs : 0 < s)
    (hrow : ∀ n, P n → (d n : ℂ)*mFourierCoeff f n + mFourierCoeff g n = 0)
    (hRes : ‖g‖ ≤ K*s*‖f‖) :
    (∑' n : Index, if P n ∧ L*s < |d n| then ‖mFourierCoeff f n‖^2 else 0) ≤
      (K/L)^2 * ‖f‖^2 := by
  classical
  let a (n : Index) : ℝ := ‖mFourierCoeff f n‖
  let b (n : Index) : ℝ := ‖mFourierCoeff g n‖
  let F (n : Index) : ℝ := if P n ∧ L*s < |d n| then a n^2 else 0
  let G (n : Index) : ℝ := ((L*s)⁻¹)^2*b n^2
  have hLs : 0 < L*s := mul_pos hL hs
  have hG : HasSum G (((L*s)⁻¹)^2*‖g‖^2) := by
    change HasSum (fun n : Index => ((L*s)⁻¹)^2*‖mFourierCoeff g n‖^2) _
    rw [← mass_eq_norm, mass_fourierCoeff]
    exact ((hasSum_sq_mFourierCoeff g).mul_left (((L*s)⁻¹)^2))
  have hDom (n : Index) : F n ≤ G n := by
    by_cases hn : P n ∧ L*s < |d n|
    · have he := congrArg norm (eq_neg_of_add_eq_zero_left (hrow n hn.1))
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg] at he
      have hle : L*s*a n ≤ b n :=
        (mul_le_mul_of_nonneg_right hn.2.le (norm_nonneg _)).trans_eq he
      have hdiv : a n ≤ (L*s)⁻¹*b n := by
        rw [← div_eq_inv_mul]
        exact (le_div_iff₀ hLs).mpr (by simpa only [mul_comm _ (L*s)] using hle)
      have hsq := pow_le_pow_left₀ (norm_nonneg (mFourierCoeff f n)) hdiv 2
      simpa only [F,G,ite_eq_left hn,mul_pow] using hsq
    · simpa only [F,ite_eq_right hn] using
        (mul_nonneg (sq_nonneg ((L*s)⁻¹)) (sq_nonneg (b n)))
  have hF : Summable F := hG.summable.of_nonneg_of_le (fun n => by
    dsimp only [F]
    split <;> positivity) hDom
  change (∑' n, F n) ≤ _
  calc
    _ ≤ ∑' n, G n := hF.tsum_le_tsum hDom hG.summable
    _ = ((L*s)⁻¹)^2*‖g‖^2 := hG.tsum_eq
    _ ≤ ((L*s)⁻¹)^2*(K*s*‖f‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg g) hRes 2) (sq_nonneg _)
    _ = (K/L)^2*‖f‖^2 := by
      field_simp [hL.ne',hs.ne']

end PeriodicAcoustic.Class66
