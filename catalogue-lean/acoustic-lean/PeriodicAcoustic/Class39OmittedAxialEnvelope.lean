import PeriodicAcoustic.Class39OmittedAxialLags
import PeriodicAcoustic.Class37AxialDerivativeEnvelope

/-! The bounded omission in Class 39 uses a second moment of the
principal coefficient and only an unweighted sum for the potential. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

theorem projectedAxialBlock_norm_le_of_pairing (W : AxialBlockFamily) (r m : ℤ)
    {e : ℝ} (he : 0 ≤ e)
    (h : ∀ {v u : CellL2}, AxialL2SupportedOn {r} v → AxialL2SupportedOn {m} u →
      ‖inner ℂ v (W r m u)‖ ≤ e*‖v‖*‖u‖) :
    ‖projectedAxialBlock W r m‖ ≤ e := by
  apply ContinuousLinearMap.opNorm_le_bound _ he
  intro f
  let u := axialL2Projection m f
  let z := axialL2Projection r (W r m u)
  change ‖z‖ ≤ e*‖f‖
  have hu : AxialL2SupportedOn {m} u := by
    simpa only [one_smul] using smul_axialL2Projection_support f m 1
  have hz : AxialL2SupportedOn {r} z := by
    simpa only [one_smul] using smul_axialL2Projection_support (W r m u) r 1
  have hfix : axialL2Projection r z = z := axialL2Projection_idempotent _ _
  have hInner := h hz hu
  have hEq : inner ℂ z (W r m u) = inner ℂ z z := by
    nth_rw 1 [← hfix]
    rw [axialL2Projection_inner]
  rw [hEq,inner_self_eq_norm_sq_to_K,norm_pow] at hInner
  change ‖(‖z‖ : ℂ)‖^2 ≤ _ at hInner
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] at hInner
  by_cases hz₀ : z = 0
  · rw [hz₀,norm_zero]
    exact mul_nonneg he (norm_nonneg _)
  · have hpositive := norm_pos_iff.mpr hz₀
    have hzbound : ‖z‖ ≤ e*‖u‖ := by
      apply (mul_le_mul_iff_right₀ hpositive).mp
      nlinarith only [hInner]
    exact hzbound.trans (mul_le_mul_of_nonneg_left (axialL2Projection_norm_le m f) he)

/-- The shift contains the real marking as well as the imaginary height. -/
def class39ShiftedAxialMomentum (s : ℂ) (r : ℤ) : ℂ :=
  ((2*Real.pi*(r:ℝ) : ℝ) : ℂ)+s

def class39OmittedBlocks (s : ℂ) (A V : CellL2 →L[ℂ] CellL2) : AxialBlockFamily :=
  fun r m => (class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m) • A + V

def class39OmittedLagBudget (N : ℕ) (s : ℂ) (eA eV : ℤ → ℝ) (j : ℤ) : ℝ :=
  (2*Real.pi*(N+1)+‖s‖)^2*(1+|(j:ℝ)|)^2*eA j + eV j

private theorem norm_momentum_le (N : ℕ) (s : ℂ) {r j : ℤ}
    (hr : |r| ≤ (N:ℤ)+|j|) :
    ‖class39ShiftedAxialMomentum s r‖ ≤ (2*Real.pi*(N+1)+‖s‖)*(1+|(j:ℝ)|) := by
  have hr' : |(r:ℝ)| ≤ (N:ℝ)+|(j:ℝ)| := by exact_mod_cast hr
  rw [class39ShiftedAxialMomentum]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  have hfirst := mul_le_mul_of_nonneg_left hr' (show 0 ≤ 2*Real.pi by positivity)
  have hsecond := mul_nonneg (show 0 ≤ 2*Real.pi*(N:ℝ)+‖s‖ by positivity) (abs_nonneg (j:ℝ))
  nlinarith only [hfirst,hsecond,Real.pi_pos]

theorem class39OmittedLagBudget_nonneg (N : ℕ) (s : ℂ) (eA eV : ℤ → ℝ)
    (hA : ∀ j, 0 ≤ eA j) (hV : ∀ j, 0 ≤ eV j) (j : ℤ) :
    0 ≤ class39OmittedLagBudget N s eA eV j := by
  unfold class39OmittedLagBudget
  exact add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hA j)) (hV j)

theorem class39OmittedLagBudget_summable (N : ℕ) (s : ℂ) (eA eV : ℤ → ℝ)
    (h0 : Summable eA) (h1 : Summable (fun j : ℤ => |(j:ℝ)| * eA j))
    (h2 : Summable (fun j : ℤ => |(j:ℝ)|^2 * eA j)) (hV : Summable eV) :
    Summable (class39OmittedLagBudget N s eA eV) := by
  refine (((h0.add (h1.mul_left 2)).add h2).mul_left ((2*Real.pi*(N+1)+‖s‖)^2)).add hV |>.congr ?_
  intro j
  simp only [class39OmittedLagBudget]
  ring

theorem class39OmittedBlock_norm_le (N : ℕ) (s : ℂ) (A V : CellL2 →L[ℂ] CellL2)
    (eA eV : ℤ → ℝ) (hEA : ∀ j, 0 ≤ eA j) (hEV : ∀ j, 0 ≤ eV j)
    (hA : ∀ r m {v u : CellL2}, AxialL2SupportedOn {r} v → AxialL2SupportedOn {m} u →
      ‖inner ℂ v (A u)‖ ≤ eA (r-m)*‖v‖*‖u‖)
    (hV : ∀ r m {v u : CellL2}, AxialL2SupportedOn {r} v → AxialL2SupportedOn {m} u →
      ‖inner ℂ v (V u)‖ ≤ eV (r-m)*‖v‖*‖u‖)
    (j r : ℤ) (hr : r ∈ omittedAxialLagRows N j) :
    ‖projectedAxialBlock (class39OmittedBlocks s A V) r (r-j)‖ ≤
      class39OmittedLagBudget N s eA eV j := by
  apply projectedAxialBlock_norm_le_of_pairing _ _ _ (class39OmittedLagBudget_nonneg N s eA eV hEA hEV j)
  intro v u hv hu
  have hDiff : r-(r-j) = j := by omega
  have ⟨hr₁,hr₂⟩ := abs_le_of_omittedAxialPair (mem_omittedAxialLagRows.mp hr)
  rw [hDiff] at hr₁ hr₂
  have hWeight : ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s (r-j)‖ ≤
      (2*Real.pi*(N+1)+‖s‖)^2*(1+|(j:ℝ)|)^2 := by
    rw [norm_mul,← mul_pow,pow_two]
    exact mul_le_mul (norm_momentum_le N s hr₁) (norm_momentum_le N s hr₂)
      (norm_nonneg _) (by positivity)
  have hPA := hA r (r-j) hv hu
  have hPV := hV r (r-j) hv hu
  rw [hDiff] at hPA hPV
  simp only [class39OmittedBlocks,add_apply,smul_apply,inner_add_right,inner_smul_right]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  calc
    _ ≤ ((2*Real.pi*(N+1)+‖s‖)^2*(1+|(j:ℝ)|)^2)*(eA j*‖v‖*‖u‖) +
        eV j*‖v‖*‖u‖ :=
      add_le_add (mul_le_mul hWeight hPA (norm_nonneg _) (by positivity)) hPV
    _ = _ := by unfold class39OmittedLagBudget; ring

/-- The principal fourth-derivative bound and a summable potential
envelope yield a single uniform tail for the shifted weak blocks. -/
theorem class39OmittedOperator_tail_of_derivative_budget
    (N : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {A₀ A₄ : ℝ} (hA₀ : 0 ≤ A₀) (hA₄ : 0 ≤ A₄)
    (h0 : ∀ x, |α x| ≤ A₀)
    (h4 : ∀ x, ‖((scalarMomentum 0)^[4] (fun y => (α y : ℂ))) x‖ ≤ A₄)
    (V : CellL2 →L[ℂ] CellL2) (eV : ℤ → ℝ)
    (hEV : ∀ j, 0 ≤ eV j) (hSV : Summable eV)
    (hV : ∀ r m {v u : CellL2}, AxialL2SupportedOn {r} v → AxialL2SupportedOn {m} u →
      ‖inner ℂ v (V u)‖ ≤ eV (r-m)*‖v‖*‖u‖)
    (S : Finset ℤ) :
    let W := class39OmittedBlocks s (axialProfileMultiplier α hα) V
    let e := class39OmittedLagBudget N s (axialDerivativeEnvelope A₀ A₄) eV
    ‖omittedAxialOperator N W - ∑ j ∈ S, omittedAxialLag N W j‖ ≤
      ∑' j : ↥((↑S : Set ℤ)ᶜ), e j := by
  dsimp only
  have heA := axialDerivativeEnvelope_nonneg hA₀ hA₄
  have hES (p : ℕ) (hp : p ≤ 2) := summable_axialDerivativeEnvelope_moment hA₀ hA₄ hp
  have hA (r m : ℤ) {v u : CellL2} (hv : AxialL2SupportedOn {r} v)
      (hu : AxialL2SupportedOn {m} u) :
      ‖inner ℂ v (axialProfileMultiplier α hα u)‖ ≤
        axialDerivativeEnvelope A₀ A₄ (r-m)*‖v‖*‖u‖ :=
    axialProfileMultiplier_inner_le_axialDerivativeEnvelope α hα hαs h0 h4 r m hv hu
  apply omittedAxialOperator_tail_le
  · exact class39OmittedLagBudget_nonneg N s _ eV heA hEV
  · apply class39OmittedLagBudget_summable N s _ eV
    · simpa only [pow_zero,one_mul] using hES 0 (by decide)
    · simpa only [pow_one] using hES 1 (by decide)
    · exact hES 2 le_rfl
    · exact hSV
  · exact class39OmittedBlock_norm_le N s (axialProfileMultiplier α hα) V _ eV heA hEV hA hV

end PeriodicAcoustic.Class39
