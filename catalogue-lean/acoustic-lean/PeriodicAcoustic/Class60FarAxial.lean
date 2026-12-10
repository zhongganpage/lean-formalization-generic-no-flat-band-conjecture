import PeriodicAcoustic.Class60SignedAxialBand

/-! The geometric-mean comparison on the far axial rows. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class60

theorem axial_anticommutator_geometric_identity {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p + q = 2 * Real.sqrt p * Real.sqrt q + (Real.sqrt p - Real.sqrt q) ^ 2 := by
  nlinarith only [Real.sq_sqrt hp, Real.sq_sqrt hq]

/-- The square-root defect gains one power of the lower momentum. -/
theorem sqrt_sub_sq_le_of_axial_band {p q L W : ℝ} (hL : 0 < L)
    (hp : L ≤ p) (hq : L ≤ q) (hW : |p - q| ≤ W) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ W ^ 2 / (4 * L) := by
  have hden : 4 * L ≤ (Real.sqrt p + Real.sqrt q) ^ 2 := by
    have hle : 2 * Real.sqrt L ≤ Real.sqrt p + Real.sqrt q := by
      linarith only [Real.sqrt_le_sqrt hp, Real.sqrt_le_sqrt hq]
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    nlinarith only [hsq, Real.sq_sqrt hL.le]
  have hprod : (Real.sqrt p - Real.sqrt q) ^ 2 * (Real.sqrt p + Real.sqrt q) ^ 2 =
      (p - q) ^ 2 := by
    rw [← mul_pow, show (Real.sqrt p - Real.sqrt q) * (Real.sqrt p + Real.sqrt q) =
      Real.sqrt p ^ 2 - Real.sqrt q ^ 2 by ring,
      Real.sq_sqrt (hL.le.trans hp), Real.sq_sqrt (hL.le.trans hq)]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (Real.sqrt p - Real.sqrt q) ^ 2 * (Real.sqrt p + Real.sqrt q) ^ 2 :=
      mul_le_mul_of_nonneg_left hden (sq_nonneg _)
    _ = (p - q) ^ 2 := hprod
    _ = |p - q| ^ 2 := (sq_abs _).symm
    _ ≤ W ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hW 2

private theorem abs_shifted_momentum_sub_le (a : ℝ) (i j : ℤ) :
    abs (|axialMomentum a i| - |axialMomentum a j|) ≤ |(i : ℝ) - (j : ℝ)| := by
  have h₁ := abs_add_le (axialMomentum a i - axialMomentum a j) (axialMomentum a j)
  have h₂ := abs_add_le (axialMomentum a j - axialMomentum a i) (axialMomentum a i)
  have hij : axialMomentum a i - axialMomentum a j = (i : ℝ) - (j : ℝ) := by
    unfold axialMomentum
    ring
  rw [sub_add_cancel, hij] at h₁
  rw [sub_add_cancel, abs_sub_comm, hij] at h₂
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem support_sum_le_card {F S : Finset ℤ} {K : ℝ} (hK : 0 ≤ K)
    (f : F → ℤ) (hf : Function.Injective f) :
    (∑ i : F, if f i ∈ S then K else 0) ≤ (S.card : ℝ) * K := by
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _i ∈ S, K := by
      apply Finset.sum_le_sum_of_injOn f hf.injOn
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_filter.mp hj).2
      · intro i hi
        exact le_rfl
      · intro i hi hn
        exact hK
    _ = _ := by simp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- Positivity of the material convolution gives coercivity of its
divided signed form on the far axial rows. The lower bound retains the
explicit Schur error from the square-root momentum defect. -/
theorem dividedSignedAxialEntry_far_lower (F S : Finset ℤ) {a θ N W M c : ℝ}
    (hθ : 0 < θ) (hN : |a| < N) (ha : W + |a| ≤ N) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hS : ∀ s ∈ S, |(s : ℝ)| ≤ W) (B : ℤ → X →L[ℂ] X)
    (hzero : ∀ s ∉ S, B s = 0) (hB : ∀ s ∈ S, ‖B s‖ ≤ M)
    (hout : ∀ i : F, N < |(i.val : ℝ)|)
    (hmat : ∀ v : PiLp 2 (fun _ : F => X),
      c * ‖v‖ ^ 2 ≤ axialQuadratic (fun i j => B (i - j)) v)
    (u : PiLp 2 (fun _ : F => X)) :
    (2 * c * (N - |a|) - (S.card : ℝ) * (M * W ^ 2 / (4 * (N - |a|)))) * ‖u‖ ^ 2 ≤
      axialQuadratic (dividedSignedAxialEntry a θ B) u := by
  let p (i : ℤ) := |axialMomentum a i|
  let L := N - |a|
  let ε := M * W ^ 2 / (4 * L)
  let v : PiLp 2 (fun _ : F => X) :=
    WithLp.toLp 2 (fun i : F => (Real.sqrt (p i.val) : ℂ) • u i)
  let R (i j : ℤ) : X →L[ℂ] X :=
    (((Real.sqrt (p i) - Real.sqrt (p j)) ^ 2 : ℝ) : ℂ) • B (i - j)
  have hL : 0 < L := sub_pos.mpr hN
  have hε : 0 ≤ ε := by
    dsimp only [ε]
    positivity
  have hp (i : F) : L ≤ p i.val := by
    have hi : |(i.val : ℝ)| ≤ p i.val + |a| := by
      simpa only [p, axialMomentum, add_neg_cancel_right, abs_neg]
        using abs_add_le (axialMomentum a i.val) (-a)
    dsimp only [L]
    linarith only [hout i, hi]
  have hmass : L * ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, v, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (abs_nonneg _), p]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i) (sq_nonneg _)
  have hEntry (i j : F) : dividedSignedAxialEntry a θ B i.val j.val =
      ((2 * Real.sqrt (p i.val) * Real.sqrt (p j.val) : ℝ) : ℂ) • B (i.val - j.val) +
        R i.val j.val := by
    by_cases hij : i.val - j.val ∈ S
    · have hw' : |(i.val : ℝ) - (j.val : ℝ)| ≤ W := by exact_mod_cast hS _ hij
      rw [dividedSignedAxialEntry_of_same_sign hθ B _ _
        (axialMomentumSign_eq_of_band_of_outer ha hw' (Or.inl (hout i)))]
      change ((p i.val + p j.val : ℝ) : ℂ) • B (i.val - j.val) = _
      rw [axial_anticommutator_geometric_identity (abs_nonneg _) (abs_nonneg _),
        Complex.ofReal_add, add_smul]
    · simp only [dividedSignedAxialEntry, hzero _ hij, R, smul_zero, add_zero]
  have hsplit : axialQuadratic (dividedSignedAxialEntry a θ B) u =
      2 * axialQuadratic (fun i j => B (i - j)) v + axialQuadratic R u := by
    simp only [axialQuadratic, PiLp.inner_apply, Class56.blockRowOperator_apply,
      inner_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hEntry i j]
    simp only [add_apply, inner_add_right, Complex.add_re, v, map_smul,
      smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hr (i j : F) : ‖R i.val j.val‖ ≤ if i.val - j.val ∈ S then ε else 0 := by
    by_cases hij : i.val - j.val ∈ S
    · rw [ite_eq_left hij]
      dsimp only [R]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
      have hw' : |(i.val : ℝ) - (j.val : ℝ)| ≤ W := by exact_mod_cast hS _ hij
      have hb := sqrt_sub_sq_le_of_axial_band hL (hp i) (hp j)
        ((abs_shifted_momentum_sub_le a i.val j.val).trans hw')
      exact (mul_le_mul hb (hB _ hij) (norm_nonneg _) (by positivity)).trans_eq (by
        dsimp only [ε]
        ring)
    · simp only [ite_eq_right hij, R, hzero _ hij, smul_zero, norm_zero, le_refl]
  let T := Class56.blockRowOperator (fun i j : F => R i.val j.val)
  have hT : ‖T‖ ≤ (S.card : ℝ) * ε := by
    apply Class56.norm_blockRowOperator_le _ (fun i j : F => if i.val - j.val ∈ S then ε else 0)
      (mul_nonneg (by positivity) hε) hr
    · intro i
      apply support_sum_le_card hε (fun j : F => i.val - j.val)
      intro j k h
      change i.val - j.val = i.val - k.val at h
      exact Subtype.ext (by omega)
    · intro j
      apply support_sum_le_card hε (fun i : F => i.val - j.val)
      intro i k h
      change i.val - j.val = k.val - j.val at h
      exact Subtype.ext (by omega)
  have hR : |axialQuadratic R u| ≤ (S.card : ℝ) * ε * ‖u‖ ^ 2 := by
    change |(⟪u, T u⟫_ℂ).re| ≤ _
    calc
      _ ≤ ‖⟪u, T u⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖u‖ * ‖T u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖T‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg _)
      _ = ‖T‖ * ‖u‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hT (sq_nonneg _)
  have hpos : c * (L * ‖u‖ ^ 2) ≤ axialQuadratic (fun i j => B (i - j)) v :=
    (mul_le_mul_of_nonneg_left hmass hc).trans (hmat v)
  have hneg := (neg_le_abs (axialQuadratic R u)).trans hR
  change (2 * c * L - (S.card : ℝ) * ε) * ‖u‖ ^ 2 ≤ _
  rw [hsplit]
  nlinarith only [hpos, hneg]

end PeriodicAcoustic.Class60
