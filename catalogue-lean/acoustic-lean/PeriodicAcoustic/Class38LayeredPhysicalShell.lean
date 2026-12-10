import PeriodicAcoustic.Class38LayeredPhysicalResidual
import PeriodicAcoustic.Class43FibreSpectralShell

/-! The mixed first-frequency pairing between actual physical spectral
shells. No optical transformation or comparison shell is used. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class43

attribute [local instance] circleHaarMeasureSpace

private theorem physicalShell_has_centeredWeakLift
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (E L : ℝ) (hL : 0 ≤ L)
    {x : CellL2} (hx : x ∈ realFibreSpectralShell A hA a ha hell hs k (E-L) (E+L)) :
    ∃ (u : formGraph k) (f : CellL2), formGraphValue k u = x ∧ ‖f‖ ≤ L*‖x‖ ∧
      ∀ w : formGraph k, weakForm A (formGraphEquiv k w) (formGraphEquiv k u) =
        inner ℂ (formGraphValue k w) (f+(E : ℂ) • formGraphValue k u) := by
  obtain ⟨y,hy,hR⟩ := realFibreSpectralShell_centeredResidual A hA a ha hell hs k E L hL hx
  obtain ⟨v,hv,hw⟩ := (realFibreOperator_mem_graph_iff_weak A hA a ha hell k x y).mp hy
  let u := (formGraphEquiv k).symm v
  have hu : formGraphEquiv k u = v := (formGraphEquiv k).apply_symm_apply v
  have hvalue : formGraphValue k u = x :=
    (congrArg FormVector.val hu).trans hv
  refine ⟨u,y-(E:ℂ) • x,hvalue,hR,fun w => ?_⟩
  rw [hu,hw (formGraphEquiv k w),hvalue,sub_add_cancel]
  rfl

/-- Two actual shell vectors in matched first Fourier channels satisfy
the physical sandwich estimate with numerator exactly twice the radius. -/
theorem layeredPhysical_shell_pairing_norm_le
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    {k l : Phase} (hli : ∀ i : Fin 3, i ≠ 1 → l i = k i) (m q : ℤ)
    (E : ℝ) {L : ℝ} (hL : 0 ≤ L)
    {u v : CellL2}
    (hu : u ∈ realFibreSpectralShell A hA a ha hell hs k (E-L) (E+L))
    (hv : v ∈ realFibreSpectralShell A hA a ha hell hs l (E-L) (E+L))
    (huc : physicalFirstChannel m u) (hvc : physicalFirstChannel (m+q) v) :
    let Δ := (2*Real.pi*((m+q:ℤ):ℝ)+l 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2
    let C := characterL2Mul (firstChannelCharacter q)
    |Δ| * ‖inner ℂ v (fieldEntryCLM A hA 1 1 (C u))‖ ≤ 2*L*‖v‖*‖u‖ := by
  dsimp only
  obtain ⟨U,f,hU,hf,hwu⟩ := physicalShell_has_centeredWeakLift A hA a ha hell hs k E L hL hu
  obtain ⟨V,g,hV,hg,hwv⟩ := physicalShell_has_centeredWeakLift A hA a ha hell hs l E L hL hv
  have h := layeredPhysical_residual_pairing_norm_le A hA hdiag hli m q E U V
    (hU.symm ▸ huc) (hV.symm ▸ hvc) f g hwu hwv (hU.symm ▸ hf) (hV.symm ▸ hg)
  dsimp only at h
  rw [hU,hV,← two_mul] at h
  exact h

end PeriodicAcoustic.Class38
