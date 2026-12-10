import Mathlib.Analysis.InnerProductSpace.l2Space

/-! A diagonal-shell residual test. A free spectral gap controls the
complement of the shell and reduces a spectral incidence to a nearby
diagonal shell entry. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class37

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The finite orthogonal projection onto the selected basis labels. -/
def shellProjection (B : HilbertBasis ι ℂ H) (S : Finset ι) (u : H) : H :=
  ∑ i ∈ S, B.repr u i • B i

theorem repr_shellProjection [DecidableEq ι] (B : HilbertBasis ι ℂ H)
    (S : Finset ι) (u : H) (n : ι) :
    B.repr (shellProjection B S u) n = if n ∈ S then B.repr u n else 0 := by
  rw [shellProjection, map_sum, lp.coeFn_sum, Finset.sum_apply]
  simp only [map_smul, HilbertBasis.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq S n (fun i => B.repr u i)

private theorem norm_mul_le_of_coeff_bound (B : HilbertBasis ι ℂ H) (x y : H)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ n, D * ‖B.repr x n‖ ≤ ‖B.repr y n‖) : D * ‖x‖ ≤ ‖y‖ := by
  have hxy : ‖(D : ℂ) • B.repr x‖ ≤ ‖B.repr y‖ := by
    apply lp.norm_mono (by norm_num)
    intro n
    simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hD] using h n
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD,
    LinearIsometryEquiv.norm_map] using hxy

private theorem norm_mul_coeff_eq_of_mode_equation {d : ℝ} {x y : ℂ}
    (h : (d : ℂ)*x+y = 0) : |d| * ‖x‖ = ‖y‖ := by
  have hh : (d : ℂ)*x = -y := eq_neg_of_add_eq_zero_left h
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg] using congrArg norm hh

/-- A lower bound for the diagonal gap outside the shell controls the
entire off-shell component, with no requirement on the operator inside. -/
theorem norm_shellComplement_le_of_diagonal_residual (B : HilbertBasis ι ℂ H)
    (S : Finset ι) (freeEnergy : ι → ℝ) (V : H →L[ℂ] H) (u : H) {F D : ℝ}
    (hD : 0 ≤ D) (heq : ∀ n, ((freeEnergy n-F : ℝ) : ℂ) * B.repr u n + B.repr (V u) n = 0)
    (hOff : ∀ n ∉ S, D ≤ |freeEnergy n-F|) :
    D * ‖u - shellProjection B S u‖ ≤ ‖V‖ * ‖u‖ := by
  classical
  refine (norm_mul_le_of_coeff_bound B _ (V u) hD (fun n => ?_)).trans (V.le_opNorm u)
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_shellProjection]
  by_cases hn : n ∈ S
  · simp [hn]
  · simp only [ite_eq_right hn, sub_zero]
    exact (mul_le_mul_of_nonneg_right (hOff n hn) (norm_nonneg _)).trans
      (norm_mul_coeff_eq_of_mode_equation (heq n)).le

private theorem repr_operator_shellProjection [DecidableEq ι] (B : HilbertBasis ι ℂ H)
    (S : Finset ι) (V₀ : H →L[ℂ] H) (u : H) (c : ℝ)
    (hDiag : ∀ i ∈ S, ∀ j ∈ S, B.repr (V₀ (B j)) i = if i = j then (c : ℂ) else 0)
    {n : ι} (hn : n ∈ S) :
    B.repr (V₀ (shellProjection B S u)) n = (c : ℂ)*B.repr u n := by
  rw [shellProjection, map_sum, map_sum, lp.coeFn_sum, Finset.sum_apply]
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem n hn]
  · rw [hDiag n hn n hn, ite_eq_left rfl, mul_comm]
  · intro j hj hjn
    rw [hDiag n hn j hj, ite_eq_right hjn.symm, mul_zero]

/-- A nonzero solution of the coefficient equations has a nearby diagonal
shell entry if the approximation and the exterior gap meet the stated
strict error bound. `K` is any upper bound for the norm of `V`. -/
theorem exists_mem_shell_of_diagonal_residual [DecidableEq ι]
    (B : HilbertBasis ι ℂ H) (S : Finset ι)
    (freeEnergy : ι → ℝ) (V V₀ : H →L[ℂ] H) (u : H) {F E c D K δ W : ℝ}
    (hu : u ≠ 0)
    (heq : ∀ n, ((freeEnergy n-F : ℝ) : ℂ) * B.repr u n + B.repr (V u) n = 0)
    (hOff : ∀ n ∉ S, D ≤ |freeEnergy n-F|) (hNorm : ‖V‖ ≤ K) (hApprox : ‖V-V₀‖ ≤ δ)
    (hDiag : ∀ i ∈ S, ∀ j ∈ S, B.repr (V₀ (B j)) i = if i = j then (c : ℂ) else 0)
    (hDK : K < D) (hmargin : K^2/(D-K) < W-|F-E|-δ) :
    ∃ n ∈ S, |freeEnergy n+c-E| < W := by
  classical
  by_contra! hbad
  let p := shellProjection B S u
  let q := u-p
  let w := (V-V₀) p + V q
  have hK : 0 ≤ K := (norm_nonneg _).trans hNorm
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hApprox
  have hD : 0 < D := hK.trans_lt hDK
  have hquot : 0 ≤ K^2/(D-K) := div_nonneg (sq_nonneg _) (sub_nonneg.mpr hDK.le)
  have hgap : 0 < W-|F-E|-δ := hquot.trans_lt hmargin
  have hdiag₀ : 0 ≤ W-|F-E| := by linarith only [hgap, hδ]
  have htail : D*‖q‖ ≤ K*‖u‖ :=
    (norm_shellComplement_le_of_diagonal_residual B S freeEnergy V u hD.le heq hOff).trans
      (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
  have hV : V u = V₀ p + w := by
    simp only [w, q, sub_apply, map_sub]
    abel
  have hside : (W-|F-E|)*‖p‖ ≤ ‖w‖ := by
    apply norm_mul_le_of_coeff_bound B p w hdiag₀
    intro n
    by_cases hn : n ∈ S
    · have hpn : B.repr p n = B.repr u n := by simp [p, repr_shellProjection, hn]
      have hV₀ : B.repr (V₀ p) n = (c : ℂ)*B.repr u n :=
        repr_operator_shellProjection B S V₀ u c hDiag hn
      have he := heq n
      rw [hV, map_add, lp.coeFn_add, Pi.add_apply, hV₀, ← hpn] at he
      have he' : ((freeEnergy n+c-F : ℝ) : ℂ)*B.repr p n + B.repr w n = 0 := by
        push_cast at he ⊢
        linear_combination he
      have habs : W-|F-E| ≤ |freeEnergy n+c-F| := by
        have hsumE : freeEnergy n+c-E = (freeEnergy n+c-F)+(F-E) := by ring
        have h₁ : |freeEnergy n+c-E| ≤ |freeEnergy n+c-F| + |F-E| := by
          rw [hsumE]
          exact abs_add_le _ _
        linarith only [h₁,hbad n hn]
      exact (mul_le_mul_of_nonneg_right habs (norm_nonneg _)).trans
        (norm_mul_coeff_eq_of_mode_equation he').le
    · simp only [p, repr_shellProjection, ite_eq_right hn, norm_zero, mul_zero, norm_nonneg]
  have hw : ‖w‖ ≤ δ*‖p‖ + K*‖q‖ := (norm_add_le _ _).trans
    (add_le_add (((V-V₀).le_opNorm p).trans (mul_le_mul_of_nonneg_right hApprox (norm_nonneg p)))
      ((V.le_opNorm q).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg q))))
  have hin : (W-|F-E|-δ)*‖p‖ ≤ K*‖q‖ := by
    linarith only [hside.trans hw]
  have hsum : p+q = u := by simp [q]
  have htri : ‖u‖ ≤ ‖p‖+‖q‖ := hsum ▸ norm_add_le p q
  have hlow : (D-K)*‖u‖ ≤ D*‖p‖ := by
    linarith only [mul_le_mul_of_nonneg_left htri hD.le, htail]
  have h1 := mul_le_mul_of_nonneg_left hlow hgap.le
  have h2 := mul_le_mul_of_nonneg_left hin hD.le
  have h3 := mul_le_mul_of_nonneg_left htail hK
  have htotal : (W-|F-E|-δ)*(D-K)*‖u‖ ≤ K^2*‖u‖ := by
    linarith only [h1,h2,h3]
  exact htotal.not_gt (mul_lt_mul_of_pos_right ((div_lt_iff₀ (sub_pos.mpr hDK)).mp hmargin)
    (norm_pos_iff.mpr hu))

end PeriodicAcoustic.Class37
