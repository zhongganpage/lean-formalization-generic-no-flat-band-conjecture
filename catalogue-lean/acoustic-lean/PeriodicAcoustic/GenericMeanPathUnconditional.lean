import PeriodicAcoustic.GenericMeanPath
import PeriodicAcoustic.AffineCollisionContinuation

/-! Generic all-energy absence along a finite Fourier tensor's fixed-mean path.
The proof uses the analytic finite-cluster continuation theorem. -/

noncomputable section

open Set

namespace PeriodicAcoustic.TrigTensor

private def meanSlope (A : TrigTensor) : Field :=
  affineField (constantTensor A.meanMatrix A.meanMatrix_symm).field A.field (-1)

private theorem meanSlope_apply (A : TrigTensor) (x : Cell) (i j : Fin 3) :
    A.meanSlope x i j = A.meanMatrix i j - A.field x i j := by
  simp only [meanSlope, affineField, constantTensor_field]
  ring

private theorem meanSlope_bound (A : TrigTensor) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x i j, |A.meanSlope x i j| ≤ b := by
  let d (i j : Fin 3) : C(Cell,ℝ) := ⟨fun x => A.meanMatrix i j - A.field x i j,
    continuous_const.sub (A.field_continuous i j)⟩
  refine ⟨∑ i,∑ j, ‖d i j‖, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _, ?_⟩
  intro x i j
  rw [meanSlope_apply]
  calc _ ≤ ‖d i j‖ := (d i j).norm_coe_le_norm x
    _ ≤ ∑ l, ‖d i l‖ := Finset.single_le_sum (fun l _ => norm_nonneg (d i l)) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (fun h _ => Finset.sum_nonneg fun l _ => norm_nonneg (d h l)) (Finset.mem_univ i)

private theorem meanPath_as_affine (A : TrigTensor) (t : ℝ) :
    (A.meanPath t).field = affineField A.field A.meanSlope t := by
  funext x i j
  rw [meanPath_field, affineField, meanSlope_apply]
  ring

/-- One second phase separates the entire spectrum from the chosen first phase
at all but countably many fixed-mean interpolation parameters. It can be chosen
on any prescribed open part of an axial phase line. -/
theorem meanPath_separated_except_countable (A : TrigTensor) {a : ℝ} (ha : 0 < a)
    (hA : RealElliptic A.field a) (k₀ q : Phase) (V : Set ℝ) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ r ∈ V, {t ∈ Icc (0 : ℝ) 1 |
      ¬ SeparatedFibres (A.meanPath t).field k₀ (Function.update q 0 r)}.Countable := by
  have h₀ : a ≤ A.meanMatrix 0 0 := by
    simpa [Fin.sum_univ_three] using A.meanMatrix_elliptic hA (0 : Cell)
      (fun i => if i = 0 then (1 : ℝ) else 0)
  obtain ⟨r,hr,hsep⟩ := constantTensor_exists_separated A.meanMatrix A.meanMatrix_symm
    (ha.trans_le h₀) k₀ q V hV hne
  obtain ⟨b,hb,hb'⟩ := A.meanSlope_bound
  have hB : BoundedField A.meanSlope := affineField_bounded _ _ (constantTensor _ _).boundedField A.boundedField _
  refine ⟨r,hr,?_⟩
  simp_rw [meanPath_as_affine]
  apply affineCollisionParameters_countable_of_pointwise_quadratic A.field A.meanSlope
    A.boundedField hB 0 1 k₀ (Function.update q 0 r) _ ha _ (β := 3*b) (by positivity)
    (quadratic_abs_le_of_entry_bound _ b hb hb') _
  · intro t x i j
    rw [← meanPath_as_affine]
    exact (A.meanPath t).field_symmetric x i j
  · intro t ht
    rw [← meanPath_as_affine]
    exact A.meanPath_elliptic hA ht
  · rwa [← meanPath_as_affine, meanPath_one_field]

/-- C013. Along the complete fixed-mean interpolation there are at most
countably many parameters carrying any flat energy. -/
theorem meanPath_flatParameters_countable_unconditional (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hA : RealElliptic A.field a) :
    {t ∈ Icc (0 : ℝ) 1 | ∃ E, Flat (A.meanPath t).field E}.Countable := by
  obtain ⟨r,_,hr⟩ := A.meanPath_separated_except_countable ha hA 0 0 univ isOpen_univ univ_nonempty
  apply hr.mono
  rintro t ⟨ht,E,he⟩
  exact ⟨ht,fun h => h E ⟨he 0, he (Function.update 0 0 r)⟩⟩

theorem meanPath_exists_noFlat_near_zero_unconditional (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hA : RealElliptic A.field a) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < min ε 1 ∧ NoFlatOn (A.meanPath t).field univ := by
  obtain ⟨t,ht,hgood⟩ := dense_iff_inter_open.mp
    ((A.meanPath_flatParameters_countable_unconditional ha hA).dense_compl ℝ)
    (Ioo 0 (min ε 1)) isOpen_Ioo (nonempty_Ioo.mpr (lt_min hε zero_lt_one))
  refine ⟨t,ht.1,ht.2,(noFlatOn_iff_not_flat _ _).mpr (fun E _ he => hgood ?_)⟩
  exact ⟨⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩, E, he⟩

/-- Every tensor admits uniformly arbitrarily close no-flat approximants at the
same ellipticity floor, with exactly the same mean and the same entrywise Fourier
zero pattern (even when the original storage uses redundant representatives). -/
theorem exists_noFlat_fixed_mean_and_support (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hA : RealElliptic A.field a) {ε : ℝ} (hε : 0 < ε) :
    ∃ A' : TrigTensor, A'.meanMatrix = A.meanMatrix ∧ A'.frequencies = A.frequencies ∧
      (∀ h i j, A'.coefficient h i j = 0 ↔ A.coefficient h i j = 0) ∧
      (∀ x i j, |A'.field x i j - A.field x i j| < ε) ∧ RealElliptic A'.field a ∧ NoFlatOn A'.field univ := by
  obtain ⟨b,hb,hbound⟩ := A.meanSlope_bound
  obtain ⟨t,ht0,ht,hgood⟩ := A.meanPath_exists_noFlat_near_zero_unconditional ha hA
    (div_pos hε (show 0 < b+1 by linarith))
  have ht1 : t < 1 := ht.trans_le (min_le_right _ _)
  refine ⟨A.meanPath t, A.meanPath_meanMatrix t, rfl, ?_, ?_, A.meanPath_elliptic hA ⟨ht0.le,ht1.le⟩, hgood⟩
  · intro h i j
    by_cases hz : h = 0
    · simp [hz]
    · have hc : ((1-t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (sub_pos.mpr ht1))
      rw [A.meanPath_nonzero_coefficient t hz, mul_eq_zero]
      exact or_iff_right hc
  · intro x i j
    have hd : (A.meanPath t).field x i j - A.field x i j = t * A.meanSlope x i j := by
      rw [meanPath_as_affine, affineField]; ring
    rw [hd, abs_mul, abs_of_pos ht0]
    have hsmall := (lt_div_iff₀ (show 0 < b+1 by linarith)).mp (ht.trans_le (min_le_left _ _))
    have hb' := mul_le_mul_of_nonneg_left (hbound x i j) ht0.le
    linarith only [hsmall,hb',ht0]

end PeriodicAcoustic.TrigTensor
