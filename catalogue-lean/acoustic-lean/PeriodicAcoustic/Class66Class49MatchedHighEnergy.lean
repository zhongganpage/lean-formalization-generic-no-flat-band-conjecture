import PeriodicAcoustic.Class66Class49Reference
import PeriodicAcoustic.Class66LiteralHighEnergy
import PeriodicAcoustic.Class66NeighborhoodCaps
import PeriodicAcoustic.PassiveRankOneThomas

/-! The literal Class 49 material yields an unconditional matched
high-energy neighborhood with no Fourier support restriction. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class39 Class60

theorem class49AxialReference_smooth :
    SmoothPeriodicScalar (fun x => (class49AxialReference.field x 0 0 : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (class49AxialReference.entry_smooth_lift 0 0)

theorem class49_halfPhase_momentum_floor (n : ℤ) :
    (1/2 : ℝ) ≤ |axialMomentum (1/2) n| := by
  by_cases hn : 0 ≤ n
  · have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
    exact (by unfold axialMomentum; linarith only [hn'] : (1/2 : ℝ) ≤ axialMomentum (1/2) n).trans
      (le_abs_self _)
  · have hn₁ : n ≤ -1 := by omega
    have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast hn₁
    exact (by unfold axialMomentum; linarith only [hn'] : (1/2 : ℝ) ≤ -axialMomentum (1/2) n).trans
      (neg_le_abs _)

private theorem class49TransverseIdentity_abs_le_one (i j : Fin 2) :
    |class49TransverseIdentity i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [class49TransverseIdentity,Matrix.one_apply]

private theorem class49MatchedField_elliptic_of_axialFloor {α : Cell → ℝ} {γ : ℝ}
    (hα : ∀ x, (1/100 : ℝ) ≤ α x) (hγ : 0 ≤ γ) :
    RealElliptic (matchedField α class49TransverseIdentity γ) (1/100) := by
  intro x v
  change (1/100 : ℝ)* (∑ i : Fin 3, v i^2) ≤ Inertia.matrixValue _ x v
  rw [matchedField_matrixValue]
  norm_num [Fin.sum_univ_succ,transverseBilinear,class49TransverseIdentity,Matrix.one_apply]
  have hAx := mul_le_mul_of_nonneg_right (hα x) (sq_nonneg (v 0))
  have hTr := mul_nonneg (mul_nonneg hγ ((by norm_num : (0:ℝ) ≤ 1/100).trans (hα x)))
    (add_nonneg (sq_nonneg (v 1)) (sq_nonneg (v 2)))
  nlinarith only [hAx,hTr,sq_nonneg (v 1),sq_nonneg (v 2)]

/-- A jointly chosen smooth neighborhood of the literal Class 49 axial
coefficient and zero shear has a common high-energy omission threshold. -/
theorem exists_class49Matched_noFlatOn_highEnergy
    (M D F : ℝ) (hM : 1 ≤ M) (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ∃ d₀ > 0, ∃ γ₀ > 0, ∃ E₀ > 0,
      ∀ (α : Cell → ℝ), SmoothPeriodicScalar (fun x => (α x : ℂ)) →
        (∀ x, |α x| ≤ M) →
        (∀ i x, |realCoordinateDeriv i α x| ≤ D) →
        (∀ i j x, |realCoordinateDeriv i (realCoordinateDeriv j α) x| ≤ D) →
        AxialDerivativesBounded 4 F α →
        AxialDerivativesBounded 4 d₀ (α-(fun x => Class49.tensor.field x 0 0)) →
        ∀ γ ∈ Icc 0 γ₀, NoFlatOn (matchedField α class49TransverseIdentity γ) (Ici E₀) := by
  obtain ⟨d,hd,γ₀,hγ₀,e₀,he₀,hHigh⟩ :=
    exists_literal_matchedField_isUnit_highEnergy class49AxialReference
      class49TransverseIdentity class49TransverseIdentity_symm class49TransverseIdentity_pos
      (1/2) Class59.theta (1/50) (1/2) (1/25) M D F
      (by norm_num [Class59.theta]) (by norm_num) (by norm_num) (by norm_num)
      (zero_le_one.trans hM) hD hF (fun i j => (class49TransverseIdentity_abs_le_one i j).trans hM)
      class49AxialReference_smooth class49AxialReference_axial_floor class49_halfPhase_momentum_floor
      class49AxialReference_line_lower (fun h => (class49AxialReference_has_nonzero_shift h).elim)
  let d₀ := min d (1/100)
  let Q := Class56.physicalScale
  have hQ : 0 < Q := Class56.physicalScale_pos
  have href : (fun x => class49AxialReference.field x 0 0) =
    (fun x => Class49.tensor.field x 0 0) :=
    funext (axialEffectiveTensor_field_axial Class49.tensor)
  refine ⟨d₀,lt_min hd (by norm_num),γ₀,hγ₀,Q*e₀,mul_pos hQ he₀,?_⟩
  intro α hs hSize hGrad hHess hDeriv hDiff γ hγ E hE
  have hFloor (x : Cell) : (1/100 : ℝ) ≤ α x := by
    have h := hDiff 0 (by decide) x
    simp only [Function.iterate_zero,id_eq,Pi.sub_apply] at h
    have hx := (abs_le.mp (h.trans (min_le_right d (1/100)))).1
    have hc := class49AxialReference_axial_floor x
    rw [axialEffectiveTensor_field_axial] at hc
    linarith only [hx,hc]
  have hDiff' : AxialDerivativesBounded 4 d (α-(fun x => class49AxialReference.field x 0 0)) := by
    rw [href]
    exact fun k hk x => (hDiff k hk x).trans (min_le_left d (1/100))
  have hEll := class49MatchedField_elliptic_of_axialFloor hFloor hγ.1
  let e := E/Q
  have he : e₀ ≤ e := (le_div_iff₀ hQ).mpr ((mul_comm e₀ Q).le.trans (mem_Ici.mp hE))
  have hInv := hHigh α hs γ hγ (fun x => (by norm_num : 0 < (1/100 : ℝ)).trans_le (hFloor x))
    hSize hGrad hHess hDeriv hDiff' (1/100) (by norm_num) hEll e he 0
  have hE' : Class56.physicalScale*e = E := by
    change Q*(E/Q) = E
    rw [mul_comm,div_mul_cancel₀ E hQ.ne']
  rw [hE'] at hInv
  exact exists_real_omission_of_complexFormPencil_isUnit _ _ (1/100) (by norm_num) hEll E _ hInv

/-- The literal benchmark high-energy neighborhood uses only
derivative closeness to the fixed Class 49 coefficient. -/
theorem exists_class49Matched_noFlatOn_highEnergy_of_near_reference :
    ∃ d₀ > 0, ∃ γ₀ > 0, ∃ E₀ > 0,
      ∀ (α : Cell → ℝ), SmoothPeriodicScalar (fun x => (α x : ℂ)) →
        MatchedProfileCloseness d₀ (α-(fun x => Class49.tensor.field x 0 0)) →
        ∀ γ ∈ Icc 0 γ₀, NoFlatOn (matchedField α class49TransverseIdentity γ) (Ici E₀) := by
  have hs : SmoothPeriodicScalar (fun x => (Class49.tensor.field x 0 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Class49.tensor.entry_smooth_lift 0 0)
  obtain ⟨B,hB,hBounds⟩ := exists_matchedProfile_neighborhood_caps _ hs
  have hB₀ := zero_le_one.trans hB
  obtain ⟨d,hd,γ₀,hγ₀,E₀,hE₀,hHigh⟩ :=
    exists_class49Matched_noFlatOn_highEnergy B B B hB hB₀ hB₀
  refine ⟨min d 1,lt_min hd zero_lt_one,γ₀,hγ₀,E₀,hE₀,fun α hα hDiff γ hγ => ?_⟩
  obtain ⟨hSize,hDer⟩ := hBounds α hα (hDiff.mono (min_le_right _ _))
  exact hHigh α hα hSize hDer.2.1 hDer.2.2 hDer.1
    (hDiff.mono (min_le_left _ _)).1 γ hγ

end PeriodicAcoustic.Class66
