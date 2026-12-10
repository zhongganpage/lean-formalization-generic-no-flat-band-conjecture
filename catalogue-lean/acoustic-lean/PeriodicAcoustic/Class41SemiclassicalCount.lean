import PeriodicAcoustic.Class41CutCircleCount
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Quantitative square-mode bracketing on a finite cut partition. The
mesh size balances the cumulative square-root error and the nodal rank
defects. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class41

/-- Sum the interval estimates with their actual reciprocal momentum
spacings. The local potentials may vary independently. -/
theorem cutCircleModes_sum_window_card_le {ι : Type*} [Fintype ι]
    (scale vmin vmax : ι → ℝ) (hscale : ∀ i, 0 ≤ scale i) {lo hi L : ℝ}
    (h : lo ≤ hi) (hOrder : ∀ i, vmin i ≤ vmax i)
    (hOsc : ∀ i, vmax i-vmin i ≤ L) :
    (∑ i, ((cutCircleModes (scale i) (hi-vmin i)).card : ℝ)) ≤
      (∑ i, ((cutCircleModes (scale i) (lo-vmax i)).card : ℝ))+
        2*(∑ i, scale i)*Real.sqrt (hi-lo+L)+2*(Fintype.card ι : ℝ) := by
  calc
    _ ≤ ∑ i, (((cutCircleModes (scale i) (lo-vmax i)).card : ℝ)+
        2*scale i*Real.sqrt (hi-lo+L)+2) := by
      apply Finset.sum_le_sum
      intro i _
      have hbound := cutCircleModes_window_card_le (hscale i)
        (show lo-vmax i ≤ hi-vmin i by linarith only [h,hOrder i])
      have hrad := Real.sqrt_le_sqrt
        (show (hi-vmin i)-(lo-vmax i) ≤ hi-lo+L by linarith only [hOsc i])
      have hpos : 0 ≤ 2*scale i := mul_nonneg (by norm_num) (hscale i)
      exact hbound.trans (add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrad hpos)) le_rfl)
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
      ring

/-- A uniform mesh with this many cuts balances the cost of the nodal
constraints and the square-root error in the per-cell count. -/
def layeredCutCellCount (N : ℝ) : ℕ := ⌈N ^ (2/3 : ℝ)⌉₊

theorem layeredCutCellCount_pos {N : ℝ} (hN : 1 ≤ N) : 0 < layeredCutCellCount N :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _)

private theorem one_le_third_rpow {N : ℝ} (hN : 1 ≤ N) : 1 ≤ N ^ (1/3 : ℝ) :=
  Real.one_le_rpow hN (by norm_num)

/-- After cutting into (J = \lceil N^{2/3}\rceil) equal pieces, the
comparison count difference and the two nodal dimension defects are
bounded by an explicit multiple of (N^{2/3}). The period is one,
the scale constant includes the fixed kinetic prefactor, and the
potential extrema are allowed to depend on all other parameters. -/
theorem cutCircleModes_uniform_mesh_count_le {N k W B lo hi : ℝ}
    (hN : 1 ≤ N) (hk : 0 ≤ k) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hE : lo ≤ hi) (hWidth : hi-lo ≤ W/N)
    (vmin vmax : Fin (layeredCutCellCount N) → ℝ)
    (hOrder : ∀ i, vmin i ≤ vmax i)
    (hOsc : ∀ i, vmax i-vmin i ≤ B/(layeredCutCellCount N : ℝ)) :
    let J := layeredCutCellCount N
    let scale := k*N/(J:ℝ)
    (∑ i, ((cutCircleModes scale (hi-vmin i)).card : ℝ))+2*(J:ℝ) ≤
      (∑ i, ((cutCircleModes scale (lo-vmax i)).card : ℝ))+
        (2*k*Real.sqrt (W+B)+8)*N ^ (2/3 : ℝ) := by
  dsimp only
  let J := layeredCutCellCount N
  let s := k*N/(J:ℝ)
  let q := N ^ (1/3 : ℝ)
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hJpos : 0 < (J:ℝ) := by exact_mod_cast layeredCutCellCount_pos hN
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hk hNpos.le) hJpos.le
  have hq : 1 ≤ q := one_le_third_rpow hN
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hq₂ : q^2 = N ^ (2/3 : ℝ) := by
    dsimp only [q]
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hNpos.le]
    congr 1
    norm_num
  have hq₃ : q^3 = N := by
    dsimp only [q]
    rw [← Real.rpow_natCast _ 3,← Real.rpow_mul hNpos.le,
      show (1/3 : ℝ)*(3:ℕ) = 1 by norm_num,Real.rpow_one]
  have hq₂N : q^2 ≤ N := by nlinarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg q),hq₃]
  have hq₂one : 1 ≤ q^2 := by nlinarith only [mul_le_mul hq hq zero_le_one hqpos.le]
  have hJ₁ : q^2 ≤ (J:ℝ) := by
    rw [hq₂]
    exact Nat.le_ceil _
  have hJ₂ : (J:ℝ) ≤ 2*q^2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ N ^ (2/3 : ℝ) by positivity)
    change (J:ℝ) < N ^ (2/3 : ℝ)+1 at h
    rw [← hq₂] at h
    linarith only [h,hq₂one]
  have hD : hi-lo+B/(J:ℝ) ≤ (W+B)/q^2 := by
    rw [add_div]
    exact add_le_add (hWidth.trans (div_le_div_of_nonneg_left hW (sq_pos_of_pos hqpos) hq₂N))
      (div_le_div_of_nonneg_left hB (sq_pos_of_pos hqpos) hJ₁)
  have hrad : Real.sqrt (hi-lo+B/(J:ℝ)) ≤ Real.sqrt (W+B)/q := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (add_nonneg (sub_nonneg.mpr hE) (div_nonneg hB hJpos.le)),
      div_pow,Real.sq_sqrt (add_nonneg hW hB)]
    exact hD
  have hsTotal : (∑ _i : Fin J, s) = k*N := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [s]
    field_simp [hJpos.ne']
  have hcount := cutCircleModes_sum_window_card_le (fun _ : Fin J => s) vmin vmax (fun _ => hs)
    hE hOrder hOsc
  rw [hsTotal,Fintype.card_fin] at hcount
  have hcost : 2*(k*N)*Real.sqrt (hi-lo+B/(J:ℝ)) ≤ 2*k*Real.sqrt (W+B)*q^2 := by
    calc
      _ ≤ 2*(k*N)*(Real.sqrt (W+B)/q) :=
        mul_le_mul_of_nonneg_left hrad (by positivity)
      _ = _ := by rw [← hq₃]; field_simp [hqpos.ne']
  rw [← hq₂]
  change (∑ i : Fin J, ((cutCircleModes s (hi-vmin i)).card : ℝ))+2*(J:ℝ) ≤
    (∑ i : Fin J, ((cutCircleModes s (lo-vmax i)).card : ℝ))+
      (2*k*Real.sqrt (W+B)+8)*q^2
  linarith only [hcount,hcost,hJ₂]

end PeriodicAcoustic.Class41
