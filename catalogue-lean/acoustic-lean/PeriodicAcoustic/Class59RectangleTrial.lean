import PeriodicAcoustic.Class59RectangleEntries

/-! The literal sine-path trial in the physical retained Fourier space. -/

noncomputable section

open Matrix UnitAddTorus
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class59

def rectangleLabels : Finset TransverseMode :=
  ((Finset.Icc (-8 : ℤ) 8).product ({0,1} : Finset ℤ)).image (fun p => rectangleMode p.1 p.2)

theorem mem_rectangleLabels (m : TransverseMode) :
    m ∈ rectangleLabels ↔ -8 ≤ m 0 ∧ m 0 ≤ 8 ∧ (m 1 = 0 ∨ m 1 = 1) := by
  unfold rectangleLabels
  constructor
  · intro hm
    obtain ⟨⟨a,b⟩,h,hEq⟩ := Finset.mem_image.mp hm
    have hp := (Finset.mem_product : (a,b) ∈ (Finset.Icc (-8:ℤ) 8) ×ˢ ({0,1} : Finset ℤ) ↔
      a ∈ Finset.Icc (-8:ℤ) 8 ∧ b ∈ ({0,1} : Finset ℤ)).mp h
    rw [← hEq]
    simpa [rectangleMode,and_assoc] using hp
  · intro hm
    have hp : (m 0,m 1) ∈ (Finset.Icc (-8:ℤ) 8) ×ˢ ({0,1} : Finset ℤ) := by
      simpa only [Finset.mem_product,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton,Prod.fst,Prod.snd,
        and_assoc] using hm
    refine Finset.mem_image.mpr ⟨(m 0,m 1),hp,?_⟩
    funext i
    fin_cases i <;> rfl

def sinePathCoefficient (n : ℤ) : ℝ :=
  if -8 ≤ n ∧ n ≤ 8 then Real.sin (Real.pi*((n : ℝ)+9)/18) else 0

theorem sinePathCoefficient_zero_outside {n : ℤ} (hn : ¬ (-8 ≤ n ∧ n ≤ 8)) :
    sinePathCoefficient n = 0 := ite_eq_right hn

private theorem sinePathCoefficient_extended {n : ℤ} (hn : -9 ≤ n ∧ n ≤ 9) :
    sinePathCoefficient n = Real.sin (Real.pi*((n : ℝ)+9)/18) := by
  by_cases h : -8 ≤ n ∧ n ≤ 8
  · exact ite_eq_left h
  · have hd : n = -9 ∨ n = 9 := by omega
    rw [sinePathCoefficient,ite_eq_right h]
    rcases hd with rfl|rfl
    · norm_num
    · rw [show Real.pi*((9 : ℤ)+9 : ℝ)/18 = Real.pi by norm_num,Real.sin_pi]

theorem sinePathCoefficient_recurrence {n : ℤ} (hn : -8 ≤ n ∧ n ≤ 8) :
    sinePathCoefficient (n-1)+sinePathCoefficient (n+1) =
      2*Real.cos (Real.pi/18)*sinePathCoefficient n := by
  rw [sinePathCoefficient_extended (show -9 ≤ n-1 ∧ n-1 ≤ 9 by omega),
    sinePathCoefficient_extended (show -9 ≤ n+1 ∧ n+1 ≤ 9 by omega),
    sinePathCoefficient_extended (show -9 ≤ n ∧ n ≤ 9 by omega)]
  have h₁ : Real.pi*(((n-1 : ℤ) : ℝ)+9)/18 =
      Real.pi*((n : ℝ)+9)/18-Real.pi/18 := by push_cast; ring
  have h₂ : Real.pi*(((n+1 : ℤ) : ℝ)+9)/18 =
      Real.pi*((n : ℝ)+9)/18+Real.pi/18 := by push_cast; ring
  rw [h₁,h₂,Real.sin_sub,Real.sin_add]
  ring

theorem sinePathCoefficient_zero : sinePathCoefficient 0 = 1 := by
  rw [sinePathCoefficient_extended (by norm_num),
    show Real.pi*((0 : ℤ)+9 : ℝ)/18 = Real.pi/2 by norm_num; ring,Real.sin_pi_div_two]

def rectangleTrialValue (c : ℤ → ℝ) (m : TransverseMode) : EuclideanSpace ℂ RetainedRow :=
  if m 1 = 0 then EuclideanSpace.single rectangleCenterRow (c (m 0) : ℂ)
  else if m 1 = 1 then EuclideanSpace.single rectangleOuterRow (-(c (m 0) : ℂ))
  else 0

private theorem rectangleTrialValue_zero_outside (c : ℤ → ℝ)
    (hc : ∀ n, ¬ (-8 ≤ n ∧ n ≤ 8) → c n = 0)
    (m : TransverseMode) (hm : m ∉ rectangleLabels) :
    rectangleTrialValue c m = 0 := by
  by_cases h : m 1 = 0 ∨ m 1 = 1
  · have h₀ : c (m 0) = 0 := hc _ (fun hr => hm ((mem_rectangleLabels m).mpr ⟨hr.1,hr.2,h⟩))
    have hz (i : RetainedRow) : EuclideanSpace.single i (0:ℂ) = 0 := by
      apply (WithLp.ext_iff 2).mpr
      funext j
      change (EuclideanSpace.single i (0:ℂ)) j = 0
      simp [PiLp.single_apply]
    simp [rectangleTrialValue,h₀,hz]
  · have h₀ : m 1 ≠ 0 := fun hz => h (Or.inl hz)
    have h₁ : m 1 ≠ 1 := fun hz => h (Or.inr hz)
    simp [rectangleTrialValue,h₀,h₁]

def rectangleTrial (c : ℤ → ℝ) (hc : ∀ n, ¬ (-8 ≤ n ∧ n ≤ 8) → c n = 0) :
    TransverseBlockL2 (EuclideanSpace ℂ RetainedRow) :=
  ⟨rectangleTrialValue c,memℓp_gen (by
    have h : Summable (fun m => ‖rectangleTrialValue c m‖^2) :=
      summable_of_ne_finset_zero (s := rectangleLabels) (fun m hm => by
        rw [rectangleTrialValue_zero_outside c hc m hm,norm_zero]; norm_num)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h)⟩

@[simp] theorem rectangleTrial_apply (c : ℤ → ℝ) (hc : ∀ n, ¬ (-8 ≤ n ∧ n ≤ 8) → c n = 0)
    (m : TransverseMode) : rectangleTrial c hc m = rectangleTrialValue c m := rfl

theorem rectangleTrial_zero_outside (c : ℤ → ℝ)
    (hc : ∀ n, ¬ (-8 ≤ n ∧ n ≤ 8) → c n = 0)
    (m : TransverseMode) (hm : m ∉ rectangleLabels) :
    rectangleTrial c hc m = 0 :=
  rectangleTrialValue_zero_outside c hc m hm

theorem rectangleTrialValue_at (c : ℤ → ℝ) (a b : ℤ) :
    rectangleTrialValue c (rectangleMode a b) =
      if b = 0 then EuclideanSpace.single rectangleCenterRow (c a : ℂ)
      else if b = 1 then EuclideanSpace.single rectangleOuterRow (-(c a : ℂ)) else 0 := by
  simp [rectangleTrialValue,rectangleMode]

private theorem matrix_apply_single (A : Matrix RetainedRow RetainedRow ℂ)
    (i j : RetainedRow) (z : ℂ) :
    Matrix.toEuclideanCLM (n := RetainedRow) (𝕜 := ℂ) A (EuclideanSpace.single j z) i =
      A i j*z := by
  rw [euclideanBlock_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro k _ h
    simp [h]

theorem matrix_apply_rectangleTrialValue (A : Matrix RetainedRow RetainedRow ℂ)
    (i : RetainedRow) (c : ℤ → ℝ) (a b : ℤ) :
    Matrix.toEuclideanCLM (n := RetainedRow) (𝕜 := ℂ) A
        (rectangleTrialValue c (rectangleMode a b)) i =
      if b = 0 then A i rectangleCenterRow*(c a : ℂ)
      else if b = 1 then A i rectangleOuterRow*(-(c a : ℂ)) else 0 := by
  rw [rectangleTrialValue_at]
  split_ifs <;> simp [matrix_apply_single]

end PeriodicAcoustic.Class59
