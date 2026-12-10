import PeriodicAcoustic.Class42AxialResolventDifference
import PeriodicAcoustic.Class43FastTransverseApproximation

/-! The wound multiplier tends to zero in pairings between any two
uniformly bounded form-domain vectors. For each fixed trigonometric
approximation the decay of the retained modes is of order one over N. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace PeriodicAcoustic.Class42

open Class43

attribute [local instance] circleHaarMeasureSpace

private theorem character_smooth (n : Index) : SmoothPeriodicScalar (mFourier n) := by
  change ContDiff ℝ ∞ (fun x : Phase => mFourier n (torusProjection x))
  simp only [mFourier,torusProjection,ContinuousMap.coe_mk,fourier_coe_apply]
  apply contDiff_prod
  intro j _
  exact Complex.contDiff_exp.comp
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j))).div_const _)

set_option maxHeartbeats 650000 in
/-- Uniformly over the real phase and over both vectors, multiplication by
a zero-fast-mean transverse winding gives a vanishing form-domain pairing.
The scalar weights bound the value and each covariant gradient separately. -/
theorem eventually_woundPairing_le
    (β : TransverseFastCell → ℝ) (hβ : Continuous β)
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    (d : ℕ → Cell → ℝ) (hd : ∀ N, BoundedPotential (d N))
    (hWind : ∀ N x, d N x = β (transverseFastPoint x (N • transversePoint x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (k : Phase) (v u : FormVector k) (V U : ℝ),
      ‖v.val‖ ≤ V → (∀ i, ‖v.grad i‖ ≤ V) →
      ‖u.val‖ ≤ U → (∀ i, ‖u.grad i‖ ≤ U) →
      ‖inner ℂ v.val (potentialOperator (d N) (hd N) u.val)‖ ≤ ε*V*U := by
  classical
  obtain ⟨S,c,hS,hApprox⟩ := exists_uniform_twoFastWinding_character_approximation
    β hβ hMean (half_pos hε)
  let q (n : TransverseFastIndex) : Index := transverseCarrier (n ∘ Sum.inl)
  let f (n : TransverseFastIndex) (x : Cell) : ℂ := c n*mFourier (n ∘ Sum.inr) x
  have hf (n : TransverseFastIndex) : SmoothPeriodicScalar (f n) :=
    contDiff_const.mul (character_smooth _)
  have hq (n : TransverseFastIndex) (hn : n ∈ S) : ∃ j : Fin 3, q n j ≠ 0 := by
    by_contra! h
    exact hS n hn (funext fun i => h i.succ)
  let j (n : TransverseFastIndex) := if h : ∃ i : Fin 3, q n i ≠ 0
    then Classical.choose h else 0
  have hj (n : TransverseFastIndex) (hn : n ∈ S) : q n (j n) ≠ 0 := by
    simpa only [j,dite_eq_left (hq n hn)] using Classical.choose_spec (hq n hn)
  let M (n : TransverseFastIndex) := ‖(⟨f n,(hf n).continuous⟩ : C(Cell,ℂ))‖
  let D (n : TransverseFastIndex) :=
    ‖(⟨scalarMomentum (j n) (f n),(smooth_scalarMomentum (hf n) (j n)).continuous⟩ : C(Cell,ℂ))‖
  let C (n : TransverseFastIndex) := (2*M n + D n)/(2*Real.pi*|(q n (j n) : ℝ)|)
  let csum := ∑ n ∈ S, C n
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (csum/(ε/2))
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (1:ℕ)] with N hN hNpos
  intro k v u V U hv hv' hu hu'
  have hV : 0 ≤ V := (norm_nonneg _).trans hv
  have hU : 0 ≤ U := (norm_nonneg _).trans hu
  have hNR : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_one.trans_le hNpos
  have hbudget : csum/(N:ℝ) ≤ ε/2 := by
    apply (div_le_iff₀ hNR).mpr
    rw [mul_comm]
    exact ((div_lt_iff₀ (half_pos hε)).mp (hN₀.trans_le (by exact_mod_cast hN))).le
  let T (n : TransverseFastIndex) := fastEnvelopeMultiplier (q n) N (f n) (hf n)
  have htail : ‖(potentialOperator (d N) (hd N) - ∑ n ∈ S, T n) u.val‖ ≤
      ε/2 * ‖u.val‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hs : ∀ᵐ x ∂(volume : Measure Cell), ((∑ n ∈ S, T n) u.val) x =
        ∑ n ∈ S, (T n u.val) x := by
      rw [sum_apply]
      filter_upwards [Lp.coeFn_finsetSum S (fun n : TransverseFastIndex => T n u.val)] with x hx
      simp only [hx,Finset.sum_apply]
    have ha : ∀ᵐ x ∂(volume : Measure Cell), ∀ n : TransverseFastIndex, n ∈ S →
        (T n u.val) x = (f n x * mFourier ((N : ℤ) • q n) x) * u.val x := by
      rw [Filter.eventually_all_finset]
      exact fun n _ => smooth_character_multiplier_ae _ _ _ _
    filter_upwards [Lp.coeFn_sub (potentialOperator (d N) (hd N) u.val)
      ((∑ n ∈ S, T n) u.val),potentialOperator_ae _ _ u.val,hs,ha] with x hx hpot hs ha
    rw [sub_apply] at ⊢
    rw [hx,Pi.sub_apply,hpot,hs]
    have he : (∑ n ∈ S, (T n u.val) x) =
        (∑ n ∈ S, c n * (mFourier ((N : ℤ) • q n) x * mFourier (n ∘ Sum.inr) x)) * u.val x := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n hn
      rw [ha n hn]
      dsimp only [f]
      ring
    rw [he,← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [hWind N x,q] using (hApprox N x).le)
      (norm_nonneg _)
  have hmode (n : TransverseFastIndex) (hn : n ∈ S) :
      ‖inner ℂ v.val (T n u.val)‖ ≤ C n/(N:ℝ)*V*U := by
    have hqn : (q n (j n) : ℝ) ≠ 0 := by exact_mod_cast hj n hn
    have hden : 0 < 2*Real.pi*(N:ℝ)*|(q n (j n) : ℝ)| := by positivity
    have hmode := smooth_fast_character_pairing_le (q n) (j n) N
      (Nat.zero_lt_one.trans_le hNpos) (hj n hn) (f n) (hf n) v u
    change _ ≤ (M n * (‖v.grad (j n)‖ * ‖u.val‖ + ‖v.val‖ * ‖u.grad (j n)‖) +
      D n * ‖v.val‖ * ‖u.val‖) / _ at hmode
    refine hmode.trans ?_
    have hM : 0 ≤ M n := norm_nonneg _
    have hD : 0 ≤ D n := norm_nonneg _
    have hVu : ‖v.grad (j n)‖ * ‖u.val‖ ≤ V*U :=
      mul_le_mul (hv' _) hu (norm_nonneg _) hV
    have hUv : ‖v.val‖ * ‖u.grad (j n)‖ ≤ V*U :=
      mul_le_mul hv (hu' _) (norm_nonneg _) hV
    have hvu : D n * ‖v.val‖ * ‖u.val‖ ≤ D n*V*U :=
      mul_le_mul (mul_le_mul_of_nonneg_left hv hD) hu (norm_nonneg _) (mul_nonneg hD hV)
    calc
      _ ≤ (M n * (V*U+V*U)+D n*V*U) / (2*Real.pi*(N:ℝ)*|(q n (j n) : ℝ)|) := by
        exact div_le_div_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hVu hUv) hM) hvu) hden.le
      _ = _ := by
        unfold C
        field_simp [hNR.ne',Real.pi_ne_zero,abs_ne_zero.mpr hqn]
        ring
  have hfull : inner ℂ v.val (potentialOperator (d N) (hd N) u.val) =
      inner ℂ v.val ((potentialOperator (d N) (hd N) - ∑ n ∈ S, T n) u.val) +
        ∑ n ∈ S, inner ℂ v.val (T n u.val) := by
    simp only [sub_apply,sum_apply,inner_sub_right,
      inner_sum,sub_add_cancel]
  have hbound : ‖inner ℂ v.val ((potentialOperator (d N) (hd N) - ∑ n ∈ S, T n) u.val)‖ ≤
      ε/2*V*U := (norm_inner_le_norm _ _).trans (by
    calc
      _ ≤ V*(ε/2*U) := mul_le_mul hv (htail.trans
        (mul_le_mul_of_nonneg_left hu (half_pos hε).le)) (norm_nonneg _) hV
      _ = _ := by ring)
  rw [hfull]
  calc
    _ ≤ ε/2*V*U + ∑ n ∈ S, C n/(N:ℝ)*V*U :=
      norm_add_le_of_le hbound ((norm_sum_le _ _).trans (Finset.sum_le_sum hmode))
    _ = ε/2*V*U + (csum/(N:ℝ))*V*U := by
      simp only [csum,Finset.sum_mul,Finset.sum_div]
    _ ≤ _ := by
      have hfinal := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget hV) hU
      linarith only [hfinal]

end PeriodicAcoustic.Class42
