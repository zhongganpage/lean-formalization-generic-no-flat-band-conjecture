import PeriodicAcoustic.FibreResolvent
import PeriodicAcoustic.AnalyticSchur
import PeriodicAcoustic.BlochGraphShear

/-! Operator-norm regularity of the negative-energy fibre inverse and
its action on Bochner L² sections over the Brillouin torus. -/

noncomputable section
open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal Topology
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

section Reference
variable (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)

include a ha hell in
private theorem pencilUnit (k : Phase) : IsUnit (formPencil A hA (-1) k) := by
  apply (isUnit_formPencil_iff_omitted A hA a ha hell (-1) k).mpr
  intro h
  exact (by norm_num : ¬ 0 ≤ (-1:ℝ)) (present_nonneg ha.le hA hell h)

theorem referenceFibreInverse_eq_ringInverse (k : Phase) :
    (referenceFibreInverse A hA a ha hell k).toContinuousLinearMap = Ring.inverse (formPencil A hA (-1) k) := by
  let h := pencilUnit A hA a ha hell k
  change (ContinuousLinearEquiv.ofUnit h.unit).symm.toContinuousLinearMap = _
  exact (Ring.inverse_unit h.unit).symm.trans (congrArg Ring.inverse h.unit_spec)

/-- The reference graph inverse is real analytic in the full operator norm. -/
theorem analyticAt_referenceFibreInverse (k : Phase) :
    AnalyticAt ℝ (fun l => (referenceFibreInverse A hA a ha hell l).toContinuousLinearMap) k := by
  have he : (fun l => (referenceFibreInverse A hA a ha hell l).toContinuousLinearMap) =
      fun l => Ring.inverse (formPencil A hA (-1) l) := funext (referenceFibreInverse_eq_ringInverse A hA a ha hell)
  rw [he]
  exact ((analyticOnNhd_inverse (𝕜 := ℝ) (A := formGraph 0 →L[ℂ] formGraph 0)) _ (pencilUnit A hA a ha hell k)).comp
    (analyticAt_formPencil A hA (-1) k)

/-- The lifted solution contains all three derivatives in the fixed graph. -/
def fibreResolventGraph (k : Phase) : CellL2 →L[ℂ] formGraph 0 :=
  (referenceFibreInverse A hA a ha hell k).toContinuousLinearMap.comp (formGraphValue 0).adjoint

theorem analyticAt_fibreResolventGraph (k : Phase) :
    AnalyticAt ℝ (fibreResolventGraph A hA a ha hell) k :=
  Schur.analyticAt_comp (analyticAt_referenceFibreInverse A hA a ha hell k) analyticAt_const

theorem analyticAt_fibreResolvent (k : Phase) :
    AnalyticAt ℝ (fibreResolvent A hA a ha hell) k :=
  Schur.analyticAt_comp analyticAt_const (analyticAt_fibreResolventGraph A hA a ha hell k)

theorem continuous_fibreResolventGraph : Continuous (fibreResolventGraph A hA a ha hell) :=
  continuous_iff_continuousAt.mpr fun k => (analyticAt_fibreResolventGraph A hA a ha hell k).continuousAt

theorem continuous_fibreResolvent : Continuous (fibreResolvent A hA a ha hell) :=
  continuous_iff_continuousAt.mpr fun k => (analyticAt_fibreResolvent A hA a ha hell k).continuousAt

/-- Positivity of the unshifted energy gives the contraction estimate
at reference energy −1, uniformly over every real momentum. -/
theorem norm_fibreResolvent_le_one (k : Phase) : ‖fibreResolvent A hA a ha hell k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  obtain ⟨u,hu,hweak⟩ := fibreResolvent_weak_equation A hA a ha hell k f
  have hen : 0 ≤ (weakForm A u u).re :=
    (mul_nonneg ha.le (tsum_nonneg fun n => mul_nonneg (modeWeight_nonneg _ _) (sq_nonneg _))).trans (weakForm_floor hA hell u)
  have h := congrArg Complex.re (hweak u)
  have hu2 : (inner ℂ u.val u.val).re = ‖u.val‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [Complex.add_re,hu2] at h
  have hC : (inner ℂ u.val f).re ≤ ‖u.val‖*‖f‖ :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  rw [one_mul,← hu]
  by_cases hzero : ‖u.val‖ = 0
  · rw [hzero]; exact norm_nonneg f
  · have hpos := lt_of_le_of_ne (norm_nonneg u.val) (Ne.symm hzero)
    apply (le_of_mul_le_mul_left ?_ hpos)
    nlinarith only [h,hC,hen]
end Reference

section Fields
variable {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup J] [NormedSpace ℂ J]

/-- An operator family continuous in angular momentum is essentially
bounded in operator norm on the half-open Brillouin chart. The operator
space itself need not be separable. -/
theorem phaseOperator_memLp (B : Phase → H →L[ℂ] J) (hB : Continuous B) :
    MemLp (fun q : Cell => B (blochPhaseLift q)) ∞ volume := by
  let lo : Phase := fun _ => -Real.pi
  let hi : Phase := fun _ => Real.pi
  have hc : IsCompact (Icc lo hi) := isCompact_Icc
  obtain ⟨C,hC⟩ := (hc.image hB.norm).bddAbove
  apply memLp_top_of_bound (hB.comp_aestronglyMeasurable blochPhaseLift_measurable.aestronglyMeasurable) C
  apply Eventually.of_forall
  intro q
  exact hC ⟨blochPhaseLift q,⟨fun j => (abs_le.mp (blochPhaseLift_abs_le_pi q j)).1,
    fun j => (abs_le.mp (blochPhaseLift_abs_le_pi q j)).2⟩,rfl⟩

/-- Apply an operator-norm continuous family fibrewise to a phase L²
section. Hölder for L∞ × L² gives a bounded complex-linear operator. -/
def continuousPhaseOperator (B : Phase → H →L[ℂ] J) (hB : Continuous B) :
    Lp H 2 (volume : Measure Cell) →L[ℂ] Lp J 2 (volume : Measure Cell) :=
  (ContinuousLinearMap.apply ℂ J (E := H)).flip.holderL volume ∞ 2 2 ((phaseOperator_memLp B hB).toLp _)

theorem continuousPhaseOperator_ae (B : Phase → H →L[ℂ] J) (hB : Continuous B)
    (f : Lp H 2 (volume : Measure Cell)) :
    (continuousPhaseOperator B hB f : Cell → J) =ᵐ[volume] fun q => B (blochPhaseLift q) (f q) := by
  let U := (phaseOperator_memLp B hB).toLp _
  have h := (ContinuousLinearMap.apply ℂ J (E := H)).flip.coeFn_holder (r := 2) U f
  filter_upwards [h, (phaseOperator_memLp B hB).coeFn_toLp] with q hq hBq
  exact hq.trans (congrArg (fun L : H →L[ℂ] J => L (f q)) hBq)
end Fields

variable (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)

def referenceResolventSection : BlochPhaseL2 CellL2 →L[ℂ] BlochPhaseL2 CellL2 :=
  continuousPhaseOperator _ (continuous_fibreResolvent A hA a ha hell)

def referenceGraphSection : BlochPhaseL2 CellL2 →L[ℂ] FixedGraphSections 0 :=
  continuousPhaseOperator _ (continuous_fibreResolventGraph A hA a ha hell)

theorem referenceResolventSection_ae (f : BlochPhaseL2 CellL2) :
    (referenceResolventSection A hA a ha hell f : Cell → CellL2) =ᵐ[volume]
      fun q => fibreResolvent A hA a ha hell (blochPhaseLift q) (f q) :=
  continuousPhaseOperator_ae _ _ _

theorem referenceGraphSection_ae (f : BlochPhaseL2 CellL2) :
    (referenceGraphSection A hA a ha hell f : Cell → formGraph 0) =ᵐ[volume]
      fun q => fibreResolventGraph A hA a ha hell (blochPhaseLift q) (f q) :=
  continuousPhaseOperator_ae _ _ _

theorem referenceResolventSection_norm_le_one : ‖referenceResolventSection A hA a ha hell‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [referenceResolventSection_ae A hA a ha hell f] with q hq
  rw [hq]
  exact ((fibreResolvent A hA a ha hell (blochPhaseLift q)).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (norm_fibreResolvent_le_one A hA a ha hell _) (norm_nonneg _)).trans_eq (one_mul _))

/-- The Bochner graph solution satisfies the physical graph equation
pointwise in phase and has the physical resolvent as its value. -/
theorem referenceGraphSection_solves_ae (f : BlochPhaseL2 CellL2) :
    ∀ᵐ q : Cell ∂volume,
      formPencil A hA (-1) (blochPhaseLift q) (referenceGraphSection A hA a ha hell f q) =
        (formGraphValue 0).adjoint (f q) ∧
      formGraphValue 0 (referenceGraphSection A hA a ha hell f q) = referenceResolventSection A hA a ha hell f q := by
  filter_upwards [referenceGraphSection_ae A hA a ha hell f, referenceResolventSection_ae A hA a ha hell f] with q hG hV
  rw [hG,hV]
  exact ⟨referenceFibreInverse_right A hA a ha hell _ _,rfl⟩

end PeriodicAcoustic
