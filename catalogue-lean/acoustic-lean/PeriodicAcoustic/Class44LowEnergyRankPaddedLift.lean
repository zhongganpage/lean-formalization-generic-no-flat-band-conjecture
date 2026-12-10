import PeriodicAcoustic.Class44RankWeightedShell
import PeriodicAcoustic.Class44PaddedCircleForm
import PeriodicAcoustic.Class38PaddedTraceTails

/-! Values in the physical padded shell lie in the range of the
one-dimensional graph lift. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The fixed-channel circle graph included in the physical form graph. -/
def paddedCirclePhysicalGraphLift (k : Phase) (m : ℤ) :
    ShiftedCircleGraph (k 2) →ₗ[ℂ] formGraph k :=
  (paddedChannelGraph k m).subtype.comp (paddedChannelGraphEquiv k m).symm.toLinearMap

theorem paddedCirclePhysicalGraphLift_injective (k : Phase) (m : ℤ) :
    Function.Injective (paddedCirclePhysicalGraphLift k m) :=
  Subtype.val_injective.comp (paddedChannelGraphEquiv k m).symm.injective

/-- A genuine physical shell with zero axial row embeds through the
circle graph lift, retaining the whole channel and its multiplicity. -/
theorem physicalChannelShell_le_range_paddedCirclePhysicalGraphLift
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (lo hi : ℝ) (m : ℤ)
    (hAx : ∀ x ∈ realFibreSpectralShell A hA a ha hell hs k lo hi, axialL2Projection 0 x = x) :
    physicalChannelShell A hA a ha hell hs k lo hi m ≤
      ((formGraphValue k).toLinearMap.comp (paddedCirclePhysicalGraphLift k m)).range := by
  intro x hx
  obtain ⟨hShell,hChan⟩ := (mem_physicalChannelShell_iff A hA a ha hell hs k lo hi m x).mp hx
  have hSupport : PaddedChannelSupport m x :=
    (paddedChannelSupport_iff_projections m x).mpr
      ⟨hAx x hShell,(firstChannelL2Projection_eq_self_iff m x).mpr hChan⟩
  obtain ⟨u,hu,_,_⟩ := realFibreSpectralShell_weak_rayleigh A hA a ha hell hs k lo hi hShell
  let g : formGraph k := (formGraphEquiv k).symm u
  have hg : formGraphValue k g = x := hu
  let v : paddedChannelGraph k m := ⟨g, show PaddedChannelSupport m (formGraphValue k g) from hg.symm ▸ hSupport⟩
  refine ⟨paddedChannelGraphEquiv k m v, ?_⟩
  change formGraphValue k ((paddedChannelGraphEquiv k m).symm
    (paddedChannelGraphEquiv k m v)).val = x
  rw [LinearEquiv.symm_apply_apply]
  exact hg

/-- The axial padding condition assures exact coverage of the
transverse physical shell by the circle graph lift. -/
theorem paddedChannelShell_le_range_paddedCirclePhysicalGraphLift
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) (hGsym : ∀ y i j, G y i j = G y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j))
    {a a₀ : ℝ} (ha : 0 ≤ a) (ha₀ : 0 < a₀)
    (hell : RealElliptic (stationaryField (fun _ => a) G 0) a₀)
    (b : TransversePhase) {E L : ℝ} (hhi : E+L < a*(2*Real.pi)^2) (m : ℤ) :
    let A := stationaryField (fun _ => a) G 0
    let hA := continuous_boundedField (stationaryField_continuous (fun _ => a) G 0 continuous_const hG)
    let hs := stationaryField_symmetric (fun _ => a) G 0 hGsym
    let k := linkedPhase b 0 0
    physicalChannelShell A hA a₀ ha₀ hell hs k (E-L) (E+L) m ≤
      ((formGraphValue k).toLinearMap.comp (paddedCirclePhysicalGraphLift k m)).range := by
  dsimp only
  apply physicalChannelShell_le_range_paddedCirclePhysicalGraphLift
  intro x hx
  rw [axialL2Projection_zero_eq_passiveMean]
  exact paddedSpectralShell_axialMean_fixed G b hG hGsym hG₀ ha ha₀ hell
    (E-L) (E+L) hhi x hx

end PeriodicAcoustic.Class44
