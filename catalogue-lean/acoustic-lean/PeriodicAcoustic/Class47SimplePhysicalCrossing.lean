import PeriodicAcoustic.Class47TransversePivotDerivative
import PeriodicAcoustic.Class47SimplePivotOmission

/-! The one-dimensional stationary crossing in the physical fibre. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class47

open Class43
attribute [local instance] circleHaarMeasureSpace

/-- A stationary fibre with a simple transverse crossing and no
mean-zero kernel direction omits the fixed crossing energy at every
sufficiently close noncentral transverse phase. -/
theorem eventually_not_present_of_stationarySimpleTransverseBranch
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
    exact basis.toBasis.ne_zero none
      (Subtype.ext (formGraph_zero_of_value_zero 0 (basis none : formGraph 0) hz))
  have hNonzero := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero hSpeed (pow_ne_zero 2 (norm_ne_zero_iff.mpr hMass)))
  obtain ⟨_,_,hData⟩ := stationaryCentralSchurMatrix_localData α G b c e hA hGsym ha hell E basis
  have hLine : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 (0,0)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hEquiv := hLine.eventually (hData.mono fun _ h => h.2)
  exact eventually_not_present_of_simpleSchurPivot (stationaryField α G c) hA E
    (fun t => stationarySchurPhase b c e (0,t))
    (fun t => stationaryCentralSchurMatrix α G b c e hA E basis (0,t)) hEquiv hPivot hNonzero

end PeriodicAcoustic.Class47
