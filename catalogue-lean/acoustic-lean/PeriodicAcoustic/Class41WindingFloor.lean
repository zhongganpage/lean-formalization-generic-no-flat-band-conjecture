import PeriodicAcoustic.Class41FastWindingApproximation

/-! Eventual uniform positivity of the winding family already bounds the
profile on the independent fast torus. -/

open Filter UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class41

/-- A closed lower bound that holds along all sufficiently large windings
of a continuous profile holds for every independent fast coordinate. -/
theorem le_of_eventually_le_fastWinding
    (f : UnitAddTorus (Fin 4) → ℝ) (hf : Continuous f) (a : ℝ)
    (h : ∀ᶠ N : ℕ in atTop, ∀ x : Cell, a ≤ f (fastCirclePoint x (N • x 1)))
    (x : Cell) (u : UnitAddCircle) :
    a ≤ f (fastCirclePoint x u) := by
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective (x 1)
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective u
  change (y : UnitAddCircle) = x 1 at hy
  let s (N : ℕ) := (v+(⌊(N:ℝ)*y-v⌋:ℝ))/N
  have hNpos : ∀ᶠ N : ℕ in atTop, 0 < (N:ℝ) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    exact_mod_cast hN
  have hError : ∀ᶠ N : ℕ in atTop, 0 ≤ y-s N ∧ y-s N ≤ (N:ℝ)⁻¹ := by
    filter_upwards [hNpos] with N hN
    have hl := Int.floor_le ((N:ℝ)*y-v)
    have ht := Int.lt_floor_add_one ((N:ℝ)*y-v)
    have hEq : s N*(N:ℝ) = v+(⌊(N:ℝ)*y-v⌋:ℝ) := div_mul_cancel₀ _ hN.ne'
    constructor
    · apply sub_nonneg.mpr
      exact (div_le_iff₀ hN).mpr (by linarith only [hl])
    · rw [← one_div]
      apply (le_div_iff₀ hN).mpr
      rw [sub_mul,hEq]
      linarith only [ht]
  have hInv : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hDiff : Tendsto (fun N => y-s N) atTop (𝓝 0) :=
    squeeze_zero' (hError.mono fun _ hN => hN.1) (hError.mono fun _ hN => hN.2) hInv
  have hs : Tendsto s atTop (𝓝 y) := by
    have hc : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
    simpa only [sub_sub_cancel,sub_zero] using hc.sub hDiff
  let w (N : ℕ) : Cell := Function.update x 1 (s N : UnitAddCircle)
  have hw : Tendsto w atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : i = 1
    · subst i
      have hCont : Continuous (fun t : ℝ => (t : UnitAddCircle)) := AddCircle.continuous_mk' 1
      simpa only [w,Function.update_self,← hy,Function.comp_def] using (hCont.tendsto y).comp hs
    · simpa only [w,Function.update_of_ne hi] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x i) atTop _)
  have hExact : ∀ᶠ N : ℕ in atTop, N • w N 1 = (v : UnitAddCircle) := by
    filter_upwards [hNpos] with N hN
    have hInt (j : ℤ) : ((j:ℝ):UnitAddCircle) = 0 := by
      have he : (j:ℝ) = j • (1:ℝ) := by simp [zsmul_eq_mul]
      rw [he,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero]
    simp only [w,Function.update_self,← AddCircle.coe_nsmul,nsmul_eq_mul,s]
    rw [mul_div_cancel₀ _ hN.ne',AddCircle.coe_add,hInt,add_zero]
  have hFast : Continuous (fun z : Cell => fastCirclePoint z (v : UnitAddCircle)) := by
    apply continuous_pi
    exact Fin.cases continuous_const (fun i => continuous_apply i)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ((hf.tendsto _).comp ((hFast.tendsto x).comp hw))
  filter_upwards [h,hExact] with N hN hex
  simpa only [hex,Function.comp_apply] using hN (w N)

end PeriodicAcoustic.Class41
