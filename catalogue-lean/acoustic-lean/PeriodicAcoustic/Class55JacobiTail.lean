import PeriodicAcoustic.Class55DominantRetention

/-! Uniform far-channel bounds for the source Jacobi pivot recurrence. -/

noncomputable section

namespace PeriodicAcoustic.Class55

/-- On the stated far part of a channel, rescaling by the axial label
gives a diagonal at least (9/2) in the original normalized units. -/
theorem rescaledJacobi_diagonal_ge (n q a u : ℝ) (hu : 0 ≤ u)
    (hn : 4*(|q|+Real.sqrt u+1) ≤ |n|) :
    (9/2 : ℝ) ≤ 4+(a^2+(n+q)^2-u)/n^2 := by
  have hq : 4*|q| ≤ |n| := by linarith [Real.sqrt_nonneg u]
  have hs : 4*Real.sqrt u ≤ |n| := by linarith [abs_nonneg q]
  have hpos : 0 < |n| := by linarith [abs_nonneg q,Real.sqrt_nonneg u]
  have htriangle : |n| ≤ |n+q|+|q| := by
    calc
      |n| = |(n+q)+(-q)| := congrArg abs (by ring)
      _ ≤ |n+q|+|q| := by simpa only [abs_neg] using abs_add_le (n+q) (-q)
  have hd : 3*|n| ≤ 4*|n+q| := by linarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 3*|n|) hd 2
  have hsu := pow_le_pow_left₀ (by positivity : 0 ≤ 4*Real.sqrt u) hs 2
  have hp' : 9*n^2 ≤ 16*(n+q)^2 := by
    simpa only [mul_pow,sq_abs,show (3 : ℝ)^2 = 9 by norm_num,
      show (4 : ℝ)^2 = 16 by norm_num] using hp
  have hs' : 16*u ≤ n^2 := by
    simpa only [mul_pow,Real.sq_sqrt hu,sq_abs,show (4 : ℝ)^2 = 16 by norm_num] using hsu
  have hn2 : 0 < n^2 := by
    rw [← sq_abs]
    exact sq_pos_of_pos hpos
  have hv : (1/2 : ℝ) ≤ (a^2+(n+q)^2-u)/n^2 :=
    (le_div_iff₀ hn2).mpr (by linarith [sq_nonneg a])
  linarith

def farJacobiPivot (a x : ℝ) : ℝ := a-(49/25 : ℝ)^2/x

theorem farJacobiPivot_ge (a x : ℝ) (ha : (9/2 : ℝ) ≤ a) (hx : (127/50 : ℝ) ≤ x) :
    (127/50 : ℝ) ≤ farJacobiPivot a x := by
  unfold farJacobiPivot
  have hpos : 0 < x := by linarith
  have hb : (49/25 : ℝ)^2/x ≤ 49/25 := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 49/25)]
  linarith

theorem farJacobiPivot_contracts (a x y : ℝ)
    (hx : (127/50 : ℝ) ≤ x) (hy : (127/50 : ℝ) ≤ y) :
    |farJacobiPivot a x-farJacobiPivot a y| ≤ (3/5 : ℝ)*|x-y| := by
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := by linarith
  have hxy : 0 < x*y := mul_pos hxp hyp
  have hn : farJacobiPivot a x-farJacobiPivot a y =
      ((49/25 : ℝ)^2/(x*y))*(x-y) := by
    unfold farJacobiPivot
    field_simp
    ring
  rw [hn,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (49/25 : ℝ)^2/(x*y))]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (div_le_iff₀ hxy).mpr
  have hh : (127/50 : ℝ)^2 ≤ x*y :=
    by simpa only [pow_two] using mul_le_mul hx hy (by norm_num : (0 : ℝ) ≤ 127/50) hxp.le
  nlinarith

theorem farJacobiPivots_ge (as : List ℝ) (h : ∀ a ∈ as, (9/2 : ℝ) ≤ a)
    (x : ℝ) (hx : (127/50 : ℝ) ≤ x) :
    (127/50 : ℝ) ≤ as.foldr farJacobiPivot x := by
  induction as with
  | nil => exact hx
  | cons a as ih =>
      exact farJacobiPivot_ge _ _ (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem farJacobiPivots_geometric (as : List ℝ) (h : ∀ a ∈ as, (9/2 : ℝ) ≤ a)
    (x y : ℝ) (hx : (127/50 : ℝ) ≤ x) (hy : (127/50 : ℝ) ≤ y) :
    |as.foldr farJacobiPivot x-as.foldr farJacobiPivot y| ≤ (3/5 : ℝ)^as.length*|x-y| := by
  induction as with
  | nil => simp
  | cons a as ih =>
      have ht : ∀ b ∈ as, (9/2 : ℝ) ≤ b := fun b hb => h b (by simp [hb])
      have hOne := farJacobiPivot_contracts a _ _
        (farJacobiPivots_ge as ht x hx) (farJacobiPivots_ge as ht y hy)
      have hRest := mul_le_mul_of_nonneg_left (ih ht) (by norm_num : (0 : ℝ) ≤ 3/5)
      simpa only [List.foldr_cons,List.length_cons,pow_succ',mul_assoc] using hOne.trans hRest

end PeriodicAcoustic.Class55
