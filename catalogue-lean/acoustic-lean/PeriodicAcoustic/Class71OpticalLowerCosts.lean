import PeriodicAcoustic.Class71WeightedSignThreshold

/-! Uniform bounded zeroth-order costs in the signed optical test. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class71

attribute [local instance] circleHaarMeasureSpace

theorem opticalWeightedMass_floor (b : C(Cell,ℝ)) (m : ℝ)
    (hm : ∀ x, m ≤ b x) (f : CellL2) :
    m * ‖f‖^2 ≤ opticalWeightedMass b f := by
  have h := opticalWeightedMass_mono (ContinuousMap.const _ m) b hm f
  have hn : (∫ x, ‖f x‖^2) = ‖f‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner f f)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => norm_sq_eq_re_inner (𝕜 := ℂ) (f x))
  simpa only [opticalWeightedMass,ContinuousMap.const_apply,integral_const_mul,hn] using h

private theorem optical_inner_abs_im_le (v u : CellL2) :
    |(inner ℂ v u).im| ≤ ‖v‖*‖u‖ :=
  (Complex.abs_im_le_norm _).trans (norm_inner_le_norm v u)

theorem exists_opticalScalarSignCost (b W : C(Cell,ℝ)) (hb : ∀ x, 0 < b x)
    (J : CellL2 →L[ℂ] CellL2) (hJ : ∀ f, ‖J f‖ ≤ ‖f‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : CellL2,
      |(inner ℂ (J f) (realProfileMul W f)).im| ≤ C*opticalWeightedMass b f := by
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    b.continuous.continuousOn
  let m := b x₀
  let Q := realProfileMul W
  refine ⟨‖Q‖/m,div_nonneg (norm_nonneg _) (hb x₀).le,fun f => ?_⟩
  have hFloor := opticalWeightedMass_floor b m (fun x => hmin (mem_univ x)) f
  have hMass := mul_le_mul_of_nonneg_left hFloor (div_nonneg (norm_nonneg Q) (hb x₀).le)
  rw [← mul_assoc,div_mul_cancel₀ _ (hb x₀).ne'] at hMass
  calc
    _ ≤ ‖J f‖*‖Q f‖ := optical_inner_abs_im_le _ _
    _ ≤ ‖f‖*(‖Q‖*‖f‖) := mul_le_mul (hJ f) (Q.le_opNorm f) (norm_nonneg _) (norm_nonneg _)
    _ = ‖Q‖*‖f‖^2 := by ring
    _ ≤ _ := hMass

/-- A bounded weak axial commutator enters the signed quadratic test
with the exact factor one half. -/
theorem exists_opticalAxialSignCost_of_boundedComm (b bbar : C(Cell,ℝ))
    (hb : ∀ x, 0 < bbar x) (JG : formGraph 0 →L[ℂ] formGraph 0)
    (C : CellL2 →L[ℂ] CellL2)
    (hC : ∀ v u,
      inner ℂ (opticalAxialMomentum (JG v)) (realProfileMul b (opticalAxialMomentum u)) -
      inner ℂ (opticalAxialMomentum v) (realProfileMul b (opticalAxialMomentum (JG u))) =
      inner ℂ (formGraphValue 0 v) (C (formGraphValue 0 u))) :
    ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ u,
      |(inner ℂ (opticalAxialMomentum (JG u)) (realProfileMul b (opticalAxialMomentum u))).im| ≤
        Ca*opticalWeightedMass bbar (formGraphValue 0 u) := by
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    bbar.continuous.continuousOn
  let m := bbar x₀
  have hm : 0 < m := hb x₀
  refine ⟨‖C‖/(2*m),div_nonneg (norm_nonneg _) (by positivity), fun u => ?_⟩
  let V := formGraphValue 0
  let M := opticalAxialMomentum
  let B := realProfileMul b
  let z := inner ℂ (M (JG u)) (B (M u))
  have hz : conj z = inner ℂ (M u) (B (M (JG u))) := by
    rw [show z = inner ℂ (M (JG u)) (B (M u)) from rfl,inner_conj_symm]
    exact realProfileMul_isSymmetric b _ _
  have hComm : z - conj z = inner ℂ (V u) (C (V u)) := by
    rw [hz]
    exact hC u u
  have hi := congrArg Complex.im hComm
  simp only [Complex.sub_im,Complex.conj_im] at hi
  have hi' : 2*z.im = (inner ℂ (V u) (C (V u))).im := by rw [← hi]; ring
  have hBound : 2*|z.im| ≤ ‖C‖*‖V u‖^2 := by
    calc
      _ = |(2:ℝ)*z.im| := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      _ = |(inner ℂ (V u) (C (V u))).im| := by rw [hi']
      _ ≤ ‖V u‖*‖C (V u)‖ := optical_inner_abs_im_le _ _
      _ ≤ ‖V u‖*(‖C‖*‖V u‖) := mul_le_mul_of_nonneg_left (C.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  have hFloor := opticalWeightedMass_floor bbar m (fun x => hmin (mem_univ x)) (V u)
  have hMass := mul_le_mul_of_nonneg_left hFloor (norm_nonneg C)
  have hProd : (2*m)*|z.im| ≤ ‖C‖*opticalWeightedMass bbar (V u) := by
    calc
      _ = m*(2*|z.im|) := by ring
      _ ≤ m*(‖C‖*‖V u‖^2) := mul_le_mul_of_nonneg_left hBound hm.le
      _ = ‖C‖*(m*‖V u‖^2) := by ring
      _ ≤ _ := hMass
  have hp : 0 < 2*m := by positivity
  change |z.im| ≤ ‖C‖/(2*m)*opticalWeightedMass bbar (V u)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hp).2 (by rwa [mul_comm])

end PeriodicAcoustic.Class71

