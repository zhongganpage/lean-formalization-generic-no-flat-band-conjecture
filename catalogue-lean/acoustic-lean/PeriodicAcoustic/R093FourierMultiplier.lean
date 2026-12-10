import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The four Fourier blocks of a multiplier conjugated by an absolute exponential weight. -/

noncomputable section

open scoped ENNReal

namespace PeriodicAcoustic.R093

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

abbrev LongitudeSequence (H : Type*) [NormedAddCommGroup H] := lp (fun _ : ℤ => H) 2

private def diagonalValue (w : ℤ → ℝ) (hw : ∀ i, |w i| ≤ 1) (f : LongitudeSequence H) :
    LongitudeSequence H := by
  let v (i : ℤ) := (w i : ℂ) • f i
  have hb (i : ℤ) : ‖v i‖ ≤ ‖f i‖ := by
    dsimp only [v]
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw i)
  exact ⟨v,(lp.memℓp f).mono' hb⟩

private def diagonal (w : ℤ → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    LongitudeSequence H →L[ℂ] LongitudeSequence H := by
  let A : LongitudeSequence H →ₗ[ℂ] LongitudeSequence H := {
    toFun := diagonalValue w hw
    map_add' := by
      intro f g
      apply lp.ext
      funext i
      change (w i : ℂ) • (f+g) i = (w i : ℂ) • f i+(w i : ℂ) • g i
      rw [lp.coeFn_add,Pi.add_apply,smul_add]
    map_smul' := by
      intro a f
      apply lp.ext
      funext i
      change (w i : ℂ) • (a • f) i = (a • diagonalValue w hw f) i
      simp only [lp.coeFn_smul,Pi.smul_apply,smul_comm (w i : ℂ) a]
      rfl }
  refine A.mkContinuous 1 (fun f => ?_)
  rw [one_mul]
  apply lp.norm_mono (by norm_num)
  intro i
  change ‖(w i : ℂ) • f i‖ ≤ ‖f i‖
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw i)

private theorem diagonal_apply (w : ℤ → ℝ) (hw : ∀ i, |w i| ≤ 1)
    (f : LongitudeSequence H) (i : ℤ) : diagonal w hw f i = (w i : ℂ) • f i := rfl

private theorem diagonal_single (w : ℤ → ℝ) (hw : ∀ i, |w i| ≤ 1) (i : ℤ) (x : H) :
    diagonal w hw (lp.single 2 i x) = lp.single 2 i ((w i : ℂ) • x) := by
  refine lp.ext (funext fun j => ?_)
  by_cases h : j = i <;> simp [diagonal_apply,lp.single_apply,h]

private theorem diagonal_norm_le_one (w : ℤ → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    ‖diagonal (H := H) w hw‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply lp.norm_mono (by norm_num)
  intro i
  rw [diagonal_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw i)

private def plusMask (i : ℤ) : ℝ := if 0 ≤ i then 1 else 0
private def minusMask (i : ℤ) : ℝ := if 0 ≤ i then 0 else 1
private def plusDamping (s : ℝ) (i : ℤ) : ℝ := if 0 ≤ i then Real.exp (-2*s*(i : ℝ)) else 0
private def minusDamping (s : ℝ) (i : ℤ) : ℝ := if 0 ≤ i then 0 else Real.exp (2*s*(i : ℝ))

private theorem masks_bound (s : ℝ) (hs : 0 ≤ s) (i : ℤ) :
    |plusMask i| ≤ 1 ∧ |minusMask i| ≤ 1 ∧ |plusDamping s i| ≤ 1 ∧ |minusDamping s i| ≤ 1 := by
  by_cases hi : 0 ≤ i
  · have hi' : 0 ≤ (i : ℝ) := by exact_mod_cast hi
    have hs' : -2*s*(i : ℝ) ≤ 0 := by nlinarith [mul_nonneg hs hi']
    simpa only [plusMask,minusMask,plusDamping,minusDamping,hi,ite_true,abs_one,abs_zero,
      le_refl,true_and,and_true,abs_of_nonneg (Real.exp_nonneg _),zero_le_one,Real.exp_le_one_iff] using hs'
  · have hi' : (i : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hi
    have hs' : 2*s*(i : ℝ) ≤ 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hs hi']
    simpa only [plusMask,minusMask,plusDamping,minusDamping,hi,ite_false,abs_one,abs_zero,
      le_refl,true_and,abs_of_nonneg (Real.exp_nonneg _),zero_le_one,Real.exp_le_one_iff] using hs'

/-- Bounded analytic translates with signed exponential Fourier
matrices give the bounded operator for the absolute exponential weight.
The scale parameter is `2 * π` times the strip displacement. -/
theorem exists_absoluteWeightedMultiplier
    (K : ℤ → H →L[ℂ] H) (P M : LongitudeSequence H →L[ℂ] LongitudeSequence H)
    {s L : ℝ} (hs : 0 ≤ s) (hP : ‖P‖ ≤ L) (hM : ‖M‖ ≤ L)
    (hPlus : ∀ i j (x : H), P (lp.single 2 j x) i =
      (Real.exp (s*((i : ℝ)-(j : ℝ))) : ℂ) • K (i-j) x)
    (hMinus : ∀ i j (x : H), M (lp.single 2 j x) i =
      (Real.exp (-s*((i : ℝ)-(j : ℝ))) : ℂ) • K (i-j) x) :
    ∃ W : LongitudeSequence H →L[ℂ] LongitudeSequence H, ‖W‖ ≤ 4*L ∧
      ∀ i j (x : H), W (lp.single 2 j x) i =
        (Real.exp (s*(|(i : ℝ)|-|(j : ℝ)|)) : ℂ) • K (i-j) x := by
  let A := diagonal (H := H) plusMask (fun i => (masks_bound s hs i).1)
  let B := diagonal (H := H) minusMask (fun i => (masks_bound s hs i).2.1)
  let A' := diagonal (H := H) (plusDamping s) (fun i => (masks_bound s hs i).2.2.1)
  let B' := diagonal (H := H) (minusDamping s) (fun i => (masks_bound s hs i).2.2.2)
  let W := A*P*A+B*M*B+A*P*B'+B*M*A'
  have hA : ‖A‖ ≤ 1 := diagonal_norm_le_one _ _
  have hB : ‖B‖ ≤ 1 := diagonal_norm_le_one _ _
  have hA' : ‖A'‖ ≤ 1 := diagonal_norm_le_one _ _
  have hB' : ‖B'‖ ≤ 1 := diagonal_norm_le_one _ _
  have hL := (norm_nonneg _).trans hP
  have hterm (T D E : LongitudeSequence H →L[ℂ] LongitudeSequence H)
      (hT : ‖T‖ ≤ L) (hD : ‖D‖ ≤ 1) (hE : ‖E‖ ≤ 1) : ‖D*T*E‖ ≤ L := by
    calc
      _ ≤ ‖D*T‖*‖E‖ := norm_mul_le _ _
      _ ≤ L*1 := by
        apply mul_le_mul _ hE (norm_nonneg _) hL
        exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hD) |>.trans hT
      _ = L := mul_one _
  refine ⟨W,?_,?_⟩
  · have hAA := hterm P A A hP hA hA
    have hBB := hterm M B B hM hB hB
    have hAB := hterm P A B' hP hA hB'
    have hBA := hterm M B A' hM hB hA'
    have hnorm : ‖W‖ ≤ ‖A*P*A‖+‖B*M*B‖+‖A*P*B'‖+‖B*M*A'‖ := by
      dsimp [W]
      exact (norm_add_le _ _).trans (add_le_add_left
        ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
    linarith only [hnorm,hAA,hBB,hAB,hBA]
  · intro i j x
    have hab : s*((i : ℝ)-(j : ℝ))+2*s*(j : ℝ) = s*((i : ℝ)+(j : ℝ)) := by ring
    have hba : s*(-(i : ℝ)+(j : ℝ))+(-2*s*(j : ℝ)) = s*(-(i : ℝ)-(j : ℝ)) := by ring
    have hbb : -s*((i : ℝ)-(j : ℝ)) = s*(-(i : ℝ)+(j : ℝ)) := by ring
    simp only [W,add_apply,mul_apply_eq_comp,
      lp.coeFn_add,Pi.add_apply,A,B,A',B',diagonal_apply,diagonal_single,hPlus,hMinus,
      map_smul,smul_smul]
    have absCast (k : ℤ) : |(k : ℝ)| = if 0 ≤ k then (k : ℝ) else -(k : ℝ) := by
      split
      · apply abs_of_nonneg
        exact_mod_cast ‹0 ≤ k›
      · apply abs_of_nonpos
        exact_mod_cast le_of_not_ge ‹¬0 ≤ k›
    rw [absCast i,absCast j]
    by_cases hi : 0 ≤ i <;> by_cases hj : 0 ≤ j
    all_goals simp only [plusMask,minusMask,plusDamping,minusDamping,hi,hj,ite_true,ite_false,
      Complex.ofReal_one,Complex.ofReal_zero,zero_mul,one_mul,mul_zero,mul_one,zero_smul,zero_add,
      add_zero,← Complex.ofReal_mul,← Real.exp_add,hab,hba,hbb,sub_neg_eq_add]

end PeriodicAcoustic.R093
