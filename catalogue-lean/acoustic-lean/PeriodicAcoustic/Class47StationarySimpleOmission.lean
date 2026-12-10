import PeriodicAcoustic.Class47SimplePivotOmission
import PeriodicAcoustic.Class47TransversePivotDerivative

/-! The stationary physical simple-crossing omission with no mean-zero
kernel direction. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Class47

open Class43
attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 950000 in
/-- When the stationary full kernel consists of the single transverse
direction, a nonzero transverse eigenvalue speed omits the energy
at every sufficiently close noncentral phase on that line. -/
theorem eventually_not_present_of_simple_stationary_transverse_branch
    {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c e : Fin 2 → ℝ) (hGsym : ∀ y i j, G y i j = G y j i)
    (hA : BoundedField (stationaryField α G c)) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (stationaryField α G c) a) (E : ℝ)
    (basis : OrthonormalBasis (Option ι) ℂ
      (formPencil (stationaryField α G c) hA E (stationarySchurPhase b c e (0,0))).ker)
    {u : ℝ → formGraph 0} {u' : formGraph 0} {energy : ℝ → ℝ} {speed : ℝ}
    (hu : HasDerivAt u u' 0) (hEnergy : HasDerivAt energy speed 0) (hE : energy 0 = E)
    (hSpeed : speed ≠ 0) (hCenter : u 0 = (basis none : formGraph 0))
    (hBranch : ∀ᶠ t in 𝓝 (0 : ℝ),
      formPencil (stationaryField α G c) hA (energy t) (stationarySchurPhase b c e (0,t)) (u t) = 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ¬ Present (stationaryField α G c) (stationarySchurPhase b c e (0,t)) E := by
  have hPivot := hasDerivAt_stationaryCentralSchurMatrix_transversePivot_of_branch
    α G b c e hGsym hA ha hell E basis hu hEnergy hE hCenter hBranch
  have hMass : formGraphValue 0 (basis none : formGraph 0) ≠ 0 := by
    intro hz
    have h := formGraph_zero_of_value_zero 0 (basis none : formGraph 0) hz
    exact basis.toBasis.ne_zero none (Subtype.ext h)
  have hNonzero := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero hSpeed (pow_ne_zero 2 (norm_ne_zero_iff.mpr hMass)))
  obtain ⟨_,_,hData⟩ := stationaryCentralSchurMatrix_localData α G b c e hA hGsym ha hell E basis
  have hLine : AnalyticAt ℝ (fun t : ℝ => ((0 : ℝ),t)) 0 :=
    analyticAt_const.prod analyticAt_id
  have hEq := (hLine.continuousAt.tendsto.eventually hData).mono fun _ ht => ht.2
  exact eventually_not_present_of_simpleSchurPivot (stationaryField α G c) hA E
    (fun t => stationarySchurPhase b c e (0,t))
    (fun t => stationaryCentralSchurMatrix α G b c e hA E basis (0,t)) hEq hPivot hNonzero

end PeriodicAcoustic.Class47
