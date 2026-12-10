import PeriodicAcoustic.Class227SparseRows

/-! A uniform integer-entry bound for both signs of the Class 227 grid. -/

open UnitAddTorus Matrix
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Inertia.R159

open Class49 Class52
open private angularEntryOutputs axialEntryOutputs from PeriodicAcoustic.Class227IntegerMatrix

private theorem abs_mul_le_of_bounds {x y X Y : ℤ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem abs_sub_le_of_abs (x y : ℤ) : |x-y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

private theorem abs_finsetSum_le_card_mul {ι : Type*} (F : Finset ι) (f : ι → ℤ) (C : ℤ)
    (h : ∀ i ∈ F, |f i| ≤ C) : |∑ i ∈ F, f i| ≤ (F.card : ℤ)*C := by
  calc
    |∑ i ∈ F, f i| ≤ ∑ i ∈ F, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ F, C := Finset.sum_le_sum h
    _ = _ := by simp

private theorem axialIndex_abs_bound (r : Index) (hr : r ∈ class227Core) : |r 0| ≤ 7 := by
  obtain ⟨h, _, _, _⟩ := (mem_class227Core r).mp hr
  exact abs_le.mpr h

private theorem angularSquare_bound (r : Index) (hr : r ∈ class227Core) :
    class227AngularSquareInt 1 r ≤ 81 ∧ class227AngularSquareInt 2 r ≤ 81 := by
  obtain ⟨_, h1, h2, _⟩ := (mem_class227Core r).mp hr
  have hs (t : ℤ) (hl : -5 ≤ t) (hu : t ≤ 4) : (2*t+1)^2 ≤ 81 := by
    have ht : |2*t+1| ≤ 9 := abs_le.mpr (by omega)
    rw [← sq_abs (2*t+1)]
    exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq (by norm_num)
  exact ⟨hs _ h1.1 h1.2, hs _ h2.1 h2.2⟩

private theorem scaledDiagonal_bound (r : Index) (hr : r ∈ class227Core) :
    |class227ScaledDiagonal r| ≤ 212600 := by
  have hrSq : |(r 0)^2| ≤ 49 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (axialIndex_abs_bound r hr) 2).trans_eq (by norm_num)
  have hm : |min (class227AngularSquareInt 1 r) (class227AngularSquareInt 2 r)| ≤ 81 := by
    rw [abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
    exact (min_le_left _ _).trans (angularSquare_bound r hr).1
  unfold class227ScaledDiagonal
  exact ((abs_sub_le_of_abs _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_mul_le_of_bounds (by norm_num : |(100 : ℤ)| ≤ 100) hrSq)
      (abs_mul_le_of_bounds (by norm_num : |(2500 : ℤ)| ≤ 2500) hm)))
    (by norm_num : |(5200 : ℤ)| ≤ 5200))).trans_eq (by norm_num)

private theorem angularAmplitude_bound (s : ℤ) (hs : |s| ≤ 1) (r l : Index) :
    |class227AngularAmplitudeInt s r l| ≤ 2 := by
  have hSign : |class227AngularSignInt l| = 1 := by unfold class227AngularSignInt; split <;> norm_num
  have hp : |(if r = l then (1 : ℤ) else 0)| ≤ 1 := by split <;> norm_num
  have hq : |(if r = l-angularAxialStep then s * class227AngularSignInt l else 0)| ≤ 1 := by
    split
    · rw [abs_mul, hSign, mul_one]
      exact hs
    · norm_num
  exact ((abs_add_le _ _).trans (add_le_add hp hq)).trans_eq (by norm_num)

private theorem scaledAngular_bound (s : ℤ) (hs : |s| ≤ 1) (r t : Index) :
    |class227ScaledAngular s r t| ≤ 405000 := by
  have hc : (angularEntryOutputs r).card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans Finset.card_le_two
  have hc' : ((angularEntryOutputs r).card : ℤ) ≤ 2 := by exact_mod_cast hc
  unfold class227ScaledAngular
  refine (abs_finsetSum_le_card_mul _ _ 202500 (fun l hl => ?_)).trans ?_
  · have hActive := (Finset.mem_filter.mp hl).2
    simp only [Bool.and_eq_true] at hActive
    have hCore : l ∈ class227Core := (class227InCore_iff l).mp hActive.1
    obtain ⟨h1, h2⟩ := angularSquare_bound l hCore
    have h1p : 0 ≤ class227AngularSquareInt 1 l := sq_nonneg _
    have h2p : 0 ≤ class227AngularSquareInt 2 l := sq_nonneg _
    have hDiff : |(|class227CornerDiffInt l|)| ≤ (81 : ℤ) := by
      rw [abs_abs, class227CornerDiffInt]
      exact abs_le.mpr ⟨by linarith only [h2, h1p], by linarith only [h1, h2p]⟩
    exact (abs_mul_le_of_bounds (abs_mul_le_of_bounds
      (abs_mul_le_of_bounds (by norm_num : |(625 : ℤ)| ≤ 625) hDiff)
      (angularAmplitude_bound s hs r l)) (angularAmplitude_bound s hs t l)).trans_eq (by norm_num)
  · exact (mul_le_mul_of_nonneg_right hc' (by norm_num : (0 : ℤ) ≤ 202500)).trans_eq (by norm_num)

private def stencilCount : Fin 5 → ℕ := ![2,2,2,4,4]
private def realAmplitudeBound : Fin 5 → ℤ := ![2,2,2,4,2]
private def imagAmplitudeBound : Fin 5 → ℤ := ![0,0,0,0,2]

private theorem axialEntryOutputs_card_le (j : Fin 5) (r t : Index) :
    (axialEntryOutputs j r t).card ≤ stencilCount j := by
  have h1 : axialEntryOutputs j r t ⊆ gaussianOutputsFrom (gaussianSquareStencil j) r :=
    fun l hl => (Finset.mem_inter.mp (Finset.mem_filter.mp hl).1).1
  refine (Finset.card_le_card h1).trans ?_
  unfold gaussianOutputsFrom
  have h := ((gaussianSquareStencil j).map (fun p => r+p.1)).toFinset_card_le
  rw [List.length_map] at h
  exact h.trans_eq (by fin_cases j <;> rfl)

private theorem gaussianAmplitude_bounds (j : Fin 5) (r l : Index) :
    |(gaussianAmplitude (gaussianSquareStencil j) r l).1| ≤ realAmplitudeBound j ∧
    |(gaussianAmplitude (gaussianSquareStencil j) r l).2| ≤ imagAmplitudeBound j := by
  fin_cases j <;>
    simp [gaussianAmplitude, gaussianSquareStencil, realAmplitudeBound, imagAmplitudeBound] <;>
    split_ifs <;> norm_num

private def gramAmplitudeBound (j : Fin 5) : ℤ := realAmplitudeBound j ^ 2 + imagAmplitudeBound j ^ 2

private theorem gramAmplitude_bounds (j : Fin 5) (r t l : Index) :
    let p := gaussianConjProduct (gaussianAmplitude (gaussianSquareStencil j) r l)
      (gaussianAmplitude (gaussianSquareStencil j) t l)
    |p.1| ≤ gramAmplitudeBound j ∧ |p.2| ≤ gramAmplitudeBound j := by
  let a := gaussianAmplitude (gaussianSquareStencil j) r l
  let b := gaussianAmplitude (gaussianSquareStencil j) t l
  have ha := gaussianAmplitude_bounds j r l
  have hb := gaussianAmplitude_bounds j t l
  constructor
  · change |a.1*b.1+a.2*b.2| ≤ gramAmplitudeBound j
    exact ((abs_add_le _ _).trans (add_le_add (abs_mul_le_of_bounds ha.1 hb.1)
      (abs_mul_le_of_bounds ha.2 hb.2))).trans_eq (by simp [gramAmplitudeBound, pow_two])
  · change |a.1*b.2-a.2*b.1| ≤ gramAmplitudeBound j
    refine (abs_sub_le_of_abs _ _).trans ((add_le_add (abs_mul_le_of_bounds ha.1 hb.2)
      (abs_mul_le_of_bounds ha.2 hb.1)).trans ?_)
    unfold gramAmplitudeBound
    nlinarith [sq_nonneg (realAmplitudeBound j - imagAmplitudeBound j)]

private def stencilContributionBound (j : Fin 5) : ℤ :=
  (squareWeightNumerator j : ℤ)*49*gramAmplitudeBound j

private theorem axialEntryContribution_bounds (j : Fin 5) (r t : Index)
    (hr : r ∈ class227Core) (ht : t ∈ class227Core) (l : Index) :
    |(scaledGaussianOutputEntry j r t l).1| ≤ stencilContributionBound j ∧
    |(scaledGaussianOutputEntry j r t l).2| ≤ stencilContributionBound j := by
  let w : ℤ := (squareWeightNumerator j : ℤ)
  have hw : |w| ≤ w := by rw [abs_of_nonneg (by positivity : 0 ≤ w)]
  have hMul : |w*(r 0)*(t 0)| ≤ w*49 :=
    (abs_mul_le_of_bounds (abs_mul_le_of_bounds hw (axialIndex_abs_bound r hr))
      (axialIndex_abs_bound t ht)).trans_eq (by ring)
  have hAmp := gramAmplitude_bounds j r t l
  exact ⟨abs_mul_le_of_bounds hMul hAmp.1, abs_mul_le_of_bounds hMul hAmp.2⟩

private theorem sumAxialContribution_bound (r t : Index) (f : Fin 5 → Index → ℤ)
    (hf : ∀ j l, |f j l| ≤ stencilContributionBound j) :
    |∑ j : Fin 5, ∑ l ∈ axialEntryOutputs j r t, f j l| ≤ 107016 := by
  have hCard (j : Fin 5) : ((axialEntryOutputs j r t).card : ℤ) ≤ stencilCount j := by
    exact_mod_cast axialEntryOutputs_card_le j r t
  have hNonneg (j : Fin 5) : 0 ≤ stencilContributionBound j := by
    unfold stencilContributionBound gramAmplitudeBound
    positivity
  calc
    _ ≤ ∑ j : Fin 5, |∑ l ∈ axialEntryOutputs j r t, f j l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 5, ((stencilCount j : ℕ) : ℤ) * stencilContributionBound j := by
      apply Finset.sum_le_sum
      intro j _
      exact (abs_finsetSum_le_card_mul _ _ _ (fun l _ => hf j l)).trans
        (mul_le_mul_of_nonneg_right (hCard j) (hNonneg j))
    _ = _ := by decide +kernel

private theorem scaledAxial_bounds (r t : Index) (hr : r ∈ class227Core) (ht : t ∈ class227Core) :
    |(class227ScaledAxial r t).1| ≤ 2675400 ∧ |(class227ScaledAxial r t).2| ≤ 2675400 := by
  have h1 := sumAxialContribution_bound r t (fun j l => (scaledGaussianOutputEntry j r t l).1)
    (fun j l => (axialEntryContribution_bounds j r t hr ht l).1)
  have h2 := sumAxialContribution_bound r t (fun j l => (scaledGaussianOutputEntry j r t l).2)
    (fun j l => (axialEntryContribution_bounds j r t hr ht l).2)
  exact ⟨(abs_mul_le_of_bounds (by norm_num : |(25 : ℤ)| ≤ 25) h1).trans_eq (by norm_num),
    (abs_mul_le_of_bounds (by norm_num : |(25 : ℤ)| ≤ 25) h2).trans_eq (by norm_num)⟩

theorem class227GridIntegerMatrix_entry_bounds (s : ℤ) (hs : |s| ≤ 1) (i j : Fin 1500) :
    |(class227GridIntegerMatrix s i j).1| ≤ (2 : ℤ)^22 ∧
    |(class227GridIntegerMatrix s i j).2| ≤ (2 : ℤ)^22 := by
  unfold class227GridIntegerMatrix
  dsimp only
  split_ifs with hActive hδ
  · simp only [Bool.and_eq_true] at hActive
    obtain ⟨hi, hj⟩ := hActive
    let r := class227GridIndex i
    let t := class227GridIndex j
    have hr : r ∈ class227Core := (class227InCore_iff r).mp hi
    have ht : t ∈ class227Core := (class227InCore_iff t).mp hj
    have hDiag : |(if r = t then class227ScaledDiagonal r else 0)| ≤ 212600 := by
      split
      · exact scaledDiagonal_bound r hr
      · norm_num
    have hAngular := scaledAngular_bound s hs r t
    obtain ⟨hRe, hIm⟩ := scaledAxial_bounds r t hr ht
    constructor
    · change |(if r = t then class227ScaledDiagonal r else 0) + class227ScaledAngular s r t +
        (class227ScaledAxial r t).1| ≤ (2 : ℤ)^22
      exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hDiag hAngular)) hRe)).trans
        (by norm_num)
    · exact hIm.trans (by norm_num)
  · norm_num
  · norm_num


end PeriodicAcoustic.Inertia.R159
