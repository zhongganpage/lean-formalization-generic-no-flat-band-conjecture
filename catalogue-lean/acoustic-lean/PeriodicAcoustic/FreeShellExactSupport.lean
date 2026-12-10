import PeriodicAcoustic.FreeShellEndpointSaturation

/-! Equality in a one-sided free kinetic comparison forces the Fourier
coefficients to live on the shell attaining the comparison value. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem eq_apply_of_summable_tsum_eq_of_le {p q : Index → ℝ}
    (hp : Summable p) (hq : Summable q) (hle : ∀ n, p n ≤ q n)
    (heq : (∑' n, p n) = ∑' n, q n) (n : Index) : p n = q n := by
  have hnonneg (j : Index) : 0 ≤ q j - p j := sub_nonneg.mpr (hle j)
  have hsum : (∑' j, (q j - p j)) = 0 := by rw [hq.tsum_sub hp, heq, sub_self]
  have hterm := (hq.sub hp).sum_le_tsum {n} (fun j _ => hnonneg j)
  rw [Finset.sum_singleton, hsum] at hterm
  exact (sub_eq_zero.mp (le_antisymm hterm (hnonneg n))).symm

/-- A saturated Fourier kinetic bound with the weights on one side of
`v` on the support is equivalent to support on the level `v`. -/
theorem kinetic_eq_iff_modeWeight_on_nonzero (k : Phase) (u : FormVector k) (v : ℝ)
    (hside : (∀ n, mFourierCoeff u.val n ≠ 0 → modeWeight k n ≤ v) ∨
      (∀ n, mFourierCoeff u.val n ≠ 0 → v ≤ modeWeight k n)) :
    kinetic k (mFourierCoeff u.val) = v * ‖u.val‖ ^ 2 ↔
      ∀ n, mFourierCoeff u.val n ≠ 0 → modeWeight k n = v := by
  let f := mFourierCoeff u.val
  let p (n : Index) := modeWeight k n * ‖f n‖^2
  let q (n : Index) := v * ‖f n‖^2
  have hp : Summable p := (gradient_parseval k u.val u.grad u.grad_coeff).summable
  have hq : Summable q := (hasSum_sq_mFourierCoeff u.val).summable.mul_left v
  have hqsum : (∑' n, q n) = v * ‖u.val‖^2 := by
    change (∑' n, v * ‖f n‖^2) = _
    rw [tsum_mul_left, show (∑' n, ‖f n‖^2) = ‖u.val‖^2 from mass_eq_norm u.val]
  constructor
  · intro h n hn
    have heq : (∑' j, p j) = ∑' j, q j := h.trans hqsum.symm
    have ht : p n = q n := by
      rcases hside with hupper | hlower
      · apply eq_apply_of_summable_tsum_eq_of_le hp hq _ heq
        intro j
        by_cases hj : f j = 0
        · simp [p,q,hj]
        · exact mul_le_mul_of_nonneg_right (hupper j hj) (sq_nonneg _)
      · symm
        apply eq_apply_of_summable_tsum_eq_of_le hq hp _ heq.symm
        intro j
        by_cases hj : f j = 0
        · simp [p,q,hj]
        · exact mul_le_mul_of_nonneg_right (hlower j hj) (sq_nonneg _)
    exact mul_right_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne' ht
  · intro h
    have heq (n : Index) : p n = q n := by
      by_cases hn : f n = 0
      · simp [p,q,hn]
      · simp only [p,q,h n hn]
    exact (tsum_congr heq).trans hqsum

/-- At either endpoint of a nonempty free-shell interval, a present energy
forces a nonzero form vector on the exact corresponding shell and saturates
the associated material bound. -/
theorem saturation_between_free_shells_exact_support (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i^2)
    (k : Phase) (S : Finset Index) (v w : ℝ)
    (hupperModes : ∀ n ∈ S, modeWeight k n ≤ v)
    (hlowerModes : ∀ n ∉ S, w ≤ modeWeight k n)
    {E : ℝ} (hEl : b*v ≤ E) (hEr : E ≤ a*w)
    (hp : Present A k E) :
    (E < a*w → E = b*v ∧ ∃ u : FormVector k, u.val ≠ 0 ∧
      (∀ n, mFourierCoeff u.val n ≠ 0 → n ∈ S ∧ modeWeight k n = v) ∧
      kinetic k (mFourierCoeff u.val) = v*‖u.val‖^2 ∧
      (weakForm A u u).re = b*kinetic k (mFourierCoeff u.val)) ∧
    (b*v < E → E = a*w ∧ ∃ u : FormVector k, u.val ≠ 0 ∧
      (∀ n, mFourierCoeff u.val n ≠ 0 → n ∉ S ∧ modeWeight k n = w) ∧
      kinetic k (mFourierCoeff u.val) = w*‖u.val‖^2 ∧
      (weakForm A u u).re = a*kinetic k (mFourierCoeff u.val)) := by
  have h := saturation_between_free_shells A hA hsym ha hb hell hupper k S v w
    hupperModes hlowerModes hEl hEr hp
  have hnot (hl : b*v < E) (hr : E < a*w) : False :=
    omitted_between_free_shells A hA hsym ha.le hb.le hell hupper k S v w hupperModes hlowerModes hl hr hp
  constructor
  · intro hlt
    obtain ⟨u,hu,hzero,hkin,hmat⟩ := h.1 hlt
    have hs (n : Index) (hn : mFourierCoeff u.val n ≠ 0) : n ∈ S := by
      by_contra hnS
      exact hn (hzero n hnS)
    have hlevel := (kinetic_eq_iff_modeWeight_on_nonzero k u v
      (Or.inl fun n hn => hupperModes n (hs n hn))).mp hkin
    exact ⟨le_antisymm (le_of_not_gt fun hgt => hnot hgt hlt) hEl,
      u,hu,fun n hn => ⟨hs n hn,hlevel n hn⟩,hkin,hmat⟩
  · intro hlt
    obtain ⟨u,hu,hzero,hkin,hmat⟩ := h.2 hlt
    have hs (n : Index) (hn : mFourierCoeff u.val n ≠ 0) : n ∉ S :=
      fun hnS => hn (hzero n hnS)
    have hlevel := (kinetic_eq_iff_modeWeight_on_nonzero k u w
      (Or.inr fun n hn => hlowerModes n (hs n hn))).mp hkin
    exact ⟨le_antisymm hEr (le_of_not_gt fun hgt => hnot hlt hgt),
      u,hu,fun n hn => ⟨hs n hn,hlevel n hn⟩,hkin,hmat⟩

end PeriodicAcoustic
