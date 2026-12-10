import PeriodicAcoustic.Class45PhysicalTiltedShell

/-! A physical mixed shell channel is included in the actual diagonal
shell at the corresponding shifted phase. The inclusion carries the
full closed energy interval and preserves the physical L² value. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class45

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Every physical channel of a tilted shell belongs to the diagonal
shell with last phase b₂+cq. Thus a missing diagonal channel excludes
the corresponding mixed channel at the same energy endpoints. -/
theorem tiltedShell_firstChannel_mem_diagonalShell
    (d : ℝ) (B F : UnitAddCircle → ℝ) (c : ℝ)
    (hA : BoundedField (tiltedLayeredField (fun _ => d) B F c))
    (hA0 : BoundedField (tiltedLayeredField (fun _ => d) B F 0))
    {a a0 : ℝ} (ha : 0 < a) (ha0 : 0 < a0)
    (hell : RealElliptic (tiltedLayeredField (fun _ => d) B F c) a)
    (hell0 : RealElliptic (tiltedLayeredField (fun _ => d) B F 0) a0)
    (hAs : ∀ x i j, tiltedLayeredField (fun _ => d) B F c x i j =
      tiltedLayeredField (fun _ => d) B F c x j i)
    (hA0s : ∀ x i j, tiltedLayeredField (fun _ => d) B F 0 x i j =
      tiltedLayeredField (fun _ => d) B F 0 x j i)
    (k : Phase) (m : ℤ) (lo hi : ℝ) {u : CellL2}
    (hu : u ∈ realFibreSpectralShell (tiltedLayeredField (fun _ => d) B F c)
      hA a ha hell hAs k lo hi) :
    firstChannelL2Projection m u ∈
      realFibreSpectralShell (tiltedLayeredField (fun _ => d) B F 0)
        hA0 a0 ha0 hell0 hA0s (tiltedChannelPhase k c m) lo hi := by
  classical
  let A := tiltedLayeredField (fun _ => d) B F c
  let A0 := tiltedLayeredField (fun _ => d) B F 0
  let l := tiltedChannelPhase k c m
  let W := realFibreSpectralShell A0 hA0 a0 ha0 hell0 hA0s l lo hi
  let Label := {E // E ∈ realFibreShellEnergies A hA a ha hell hAs k lo hi}
  have hinv (i j : Fin 3) : PassiveInvariantScalar {1} (fun x => A x i j) :=
    stationary_layered_passiveInvariant_first
      (fun z => B z+c^2*F z) (fun z => c*F z) F d i j
  obtain ⟨v,hv⟩ := hu
  change (∑ j : Label, (v j : CellL2)) = u at hv
  change firstChannelL2Projection m u ∈ W
  rw [← hv,map_sum]
  refine W.sum_mem (fun j _ => ?_)
  let E : ℝ := j.1
  let x : CellL2 := (v j : CellL2)
  let y := firstChannelL2Projection m x
  change y ∈ W
  by_cases hy : y = 0
  · rw [hy]
    exact W.zero_mem
  have hE := (mem_realFibreShellEnergies A hA a ha hell hAs k lo hi E).mp j.2
  have hx : (x,(E:ℂ) • x) ∈ (realFibreOperator A hA a ha hell k).graph :=
    (fibreEigenTest_eq_zero_iff_graph A hA a ha hell E k x).mp (v j).2
  have hx' : (y,(E:ℂ) • y) ∈ (realFibreOperator A hA a ha hell k).graph := by
    simpa only [y,map_smul] using firstChannelL2Projection_mem_graph A hA hinv a ha hell k m hx
  obtain ⟨f,hf,hw⟩ := (realFibreOperator_mem_graph_iff_weak A hA a ha hell k _ _).mp hx'
  let U := (formGraphEquiv k).symm f
  let V := formGraphShift k l U
  have hUform : formGraphEquiv k U = f := (formGraphEquiv k).apply_symm_apply f
  have hU : formGraphValue k U = y := (congrArg FormVector.val hUform).trans hf
  have hV : formGraphValue l V = y := (formGraphValue_shift k l U).trans hU
  have hChannel : physicalFirstChannel m (formGraphValue k U) := by
    rw [hU]
    exact (firstChannelL2Projection_eq_self_iff _ _).mp
      (firstChannelL2Projection_idempotent _ _)
  have hWeak (w : formGraph k) :
      weakForm A (formGraphEquiv k w) (formGraphEquiv k U) =
        inner ℂ (formGraphValue k w) (0+(E:ℂ) • formGraphValue k U) := by
    rw [hUform,hw (formGraphEquiv k w),hU,zero_add]
    rfl
  have hWeakV (w : formGraph l) :
      weakForm A0 (formGraphEquiv l w) (formGraphEquiv l V) =
        inner ℂ (formGraphValue l w) ((E:ℂ) • y) := by
    have hh := tiltedChannel_shift_centeredWeakResidual d B F c hA0 m E U 0 hChannel hWeak w
    change _ = inner ℂ (formGraphValue l w)
      (firstChannelL2Projection m 0+(E:ℂ) • formGraphValue l V) at hh
    simpa only [map_zero,zero_add,hV] using hh
  have hPresent : Present A0 l E := by
    have hVval : (formGraphEquiv l V).val = y := hV
    refine ⟨formGraphEquiv l V,by rwa [hVval],fun w => ?_⟩
    have hw' := hWeakV ((formGraphEquiv l).symm w)
    rw [(formGraphEquiv l).apply_symm_apply] at hw'
    have hval : formGraphValue l ((formGraphEquiv l).symm w) = w.val :=
      congrArg FormVector.val ((formGraphEquiv l).apply_symm_apply w)
    rw [hval,inner_smul_right] at hw'
    rw [hVval]
    exact hw'
  have hGraph : (y,(E:ℂ) • y) ∈ (realFibreOperator A0 hA0 a0 ha0 hell0 l).graph := by
    apply (realFibreOperator_mem_graph_iff_weak A0 hA0 a0 ha0 hell0 l _ _).mpr
    refine ⟨formGraphEquiv l V,hV,fun w => ?_⟩
    have hw' := hWeakV ((formGraphEquiv l).symm w)
    rw [(formGraphEquiv l).apply_symm_apply] at hw'
    have hval : formGraphValue l ((formGraphEquiv l).symm w) = w.val :=
      congrArg FormVector.val ((formGraphEquiv l).apply_symm_apply w)
    rwa [hval] at hw'
  exact fibreEigenTest_ker_le_realFibreSpectralShell A0 hA0 a0 ha0 hell0 hA0s l lo hi hE.1 hPresent
    ((fibreEigenTest_eq_zero_iff_graph A0 hA0 a0 ha0 hell0 E l y).mpr hGraph)

end PeriodicAcoustic.Class45

