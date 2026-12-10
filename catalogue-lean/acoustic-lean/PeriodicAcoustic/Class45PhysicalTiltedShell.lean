import PeriodicAcoustic.Class45CompensatedShellNorm
import PeriodicAcoustic.Class45TiltedChannel
import PeriodicAcoustic.Class38LayeredFirstChannelShell

/-! The compensated comparison on the actual shell of the mixed layered
fibre, with the individual diagonal phases supplied by its channels. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace BigOperators ContDiff

namespace PeriodicAcoustic.Class45

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem graphValue_injective (k : Phase) : Function.Injective (formGraphValue k) := by
  intro u v h
  apply sub_eq_zero.mp
  exact formGraph_zero_of_value_zero k (u-v) (by rw [map_sub,h,sub_self])

private theorem formGraphValue_symm_equiv (k : Phase) (u : FormVector k) :
    formGraphValue k ((formGraphEquiv k).symm u) = u.val := by
  change (formGraphEquiv k ((formGraphEquiv k).symm u)).val = u.val
  rw [(formGraphEquiv k).apply_symm_apply]

private theorem firstChannelFormProjection_fixed_of_support {k : Phase} (m : ℤ) (u : formGraph k)
    (hu : physicalFirstChannel m (formGraphValue k u)) :
    firstChannelFormProjection m (formGraphEquiv k u) = formGraphEquiv k u := by
  apply (formGraphEquiv k).symm.injective
  apply graphValue_injective k
  rw [formGraphValue_symm_equiv,formGraphValue_symm_equiv,firstChannelFormProjection_value]
  exact (firstChannelL2Projection_eq_self_iff _ _).mpr hu

private theorem zeroTilt_eq_diagonal (d : ℝ) (B F : UnitAddCircle → ℝ) :
    tiltedLayeredField (fun _ => d) B F 0 =
      stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0 := by
  have hB : (fun z => B z+(0:ℝ)^2*F z) = B := by funext z; simp
  have hJ : (fun z => (0:ℝ)*F z) = (0 : UnitAddCircle → ℝ) := by funext z; simp
  rw [tiltedLayeredField,hB,hJ]

/-- The physical weak residual in one mixed channel is the diagonal
weak residual at its shifted last phase, with the same physical value.
The residual undergoes only the channel projection. -/
theorem tiltedChannel_shift_centeredWeakResidual
    (d : ℝ) (B F : UnitAddCircle → ℝ) (c : ℝ)
    (hA0 : BoundedField (tiltedLayeredField (fun _ => d) B F 0))
    {k : Phase} (m : ℤ) (E : ℝ) (u : formGraph k) (f : CellL2)
    (hu : physicalFirstChannel m (formGraphValue k u))
    (hf : ∀ w : formGraph k,
      weakForm (tiltedLayeredField (fun _ => d) B F c) (formGraphEquiv k w) (formGraphEquiv k u) =
        inner ℂ (formGraphValue k w) (f+(E : ℂ) • formGraphValue k u)) :
    let l := tiltedChannelPhase k c m
    let V := formGraphShift k l u
    ∀ w : formGraph l,
      weakForm (tiltedLayeredField (fun _ => d) B F 0) (formGraphEquiv l w) (formGraphEquiv l V) =
        inner ℂ (formGraphValue l w)
          (firstChannelL2Projection m f+(E : ℂ) • formGraphValue l V) := by
  dsimp only
  let l := tiltedChannelPhase k c m
  let V := formGraphShift k l u
  let A0 := tiltedLayeredField (fun _ => d) B F 0
  let A := tiltedLayeredField (fun _ => d) B F c
  let P := firstChannelL2Projection m
  intro w
  let W := (formGraphEquiv l).symm (firstChannelFormProjection m (formGraphEquiv l w))
  let X := formGraphShift l k W
  have hX : formGraphValue k X = P (formGraphValue l w) := by
    rw [show formGraphValue k X = formGraphValue l W from formGraphValue_shift l k W]
    exact (formGraphValue_symm_equiv l _).trans (firstChannelFormProjection_value _ _)
  have hVW : formGraphValue l V = formGraphValue k u := formGraphValue_shift k l u
  have hVS : physicalFirstChannel m (formGraphValue l V) := hVW.symm ▸ hu
  have hXS : physicalFirstChannel m (formGraphValue k X) := by
    rw [hX]
    exact (firstChannelL2Projection_eq_self_iff _ _).mp
      (firstChannelL2Projection_idempotent _ _)
  have hXW : formGraphShift k l X = W := by
    simpa only [X,formGraphShift_symm] using (formGraphShift k l).apply_symm_apply W
  have hW : formGraphEquiv l W = firstChannelFormProjection m (formGraphEquiv l w) :=
    (formGraphEquiv l).apply_symm_apply _
  have hVProj := firstChannelFormProjection_fixed_of_support m V hVS
  have hA0Inv (i j : Fin 3) : PassiveInvariantScalar {1} (fun x => A0 x i j) := by
    simp only [A0,zeroTilt_eq_diagonal]
    exact stationary_layered_passiveInvariant_first B 0 F d i j
  have hComparison := tiltedLayered_weakForm_eq_channel (fun _ => d) B F c m u X hu hXS
  change weakForm A (formGraphEquiv k X) (formGraphEquiv k u) =
    weakForm A0 (formGraphEquiv l (formGraphShift k l X)) (formGraphEquiv l V) at hComparison
  rw [hXW] at hComparison
  have hb : P (formGraphValue k u) = formGraphValue k u :=
    (firstChannelL2Projection_eq_self_iff _ _).mpr hu
  change weakForm A0 (formGraphEquiv l w) (formGraphEquiv l V) = _
  calc
    _ = weakForm A0 (formGraphEquiv l W) (formGraphEquiv l V) := by
      rw [hW,← firstChannelFormProjection_weakForm A0 hA0 hA0Inv,hVProj]
    _ = weakForm A (formGraphEquiv k X) (formGraphEquiv k u) := hComparison.symm
    _ = _ := by
      rw [hf X,hX,firstChannelL2Projection_inner,map_add,map_smul,hb,hVW]

set_option maxHeartbeats 1000000 in
/-- On the actual mixed layered shell the last phase difference of a
matched hop is \(cw+2πs\). Its compensated pairing loses only one
covariant derivative and one derivative of the bounded envelope. -/
theorem tiltedLayered_shell_compensatedPairing_norm_le
    (d : ℝ) (B F : UnitAddCircle → ℝ) (c : ℝ)
    (hA : BoundedField (tiltedLayeredField (fun _ => d) B F c))
    (hA0 : BoundedField (tiltedLayeredField (fun _ => d) B F 0))
    {a a0 : ℝ} (ha : 0 < a) (ha0 : 0 < a0)
    (hell : RealElliptic (tiltedLayeredField (fun _ => d) B F c) a)
    (hell0 : RealElliptic (tiltedLayeredField (fun _ => d) B F 0) a0)
    (hAs : ∀ x i j, tiltedLayeredField (fun _ => d) B F c x i j =
      tiltedLayeredField (fun _ => d) B F c x j i)
    (h e : Cell → ℂ) (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (tiltedLayeredField (fun _ => d) B F 0 x 1 1 : ℂ)*h x = e x)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    (k : Phase) (m r s : ℤ) (E : ℝ) {L : ℝ} (hL : 0 ≤ L) (hEL : 0 ≤ E+L)
    {u v : CellL2}
    (hu : u ∈ realFibreSpectralShell (tiltedLayeredField (fun _ => d) B F c)
      hA a ha hell hAs k (E-L) (E+L))
    (hv : v ∈ realFibreSpectralShell (tiltedLayeredField (fun _ => d) B F c)
      hA a ha hell hAs k (E-L) (E+L))
    (huc : physicalFirstChannel m u) (hvc : physicalFirstChannel (m+r) v)
    {Hmax Dmax Fmax : ℝ} (hH : ∀ x, ‖h x‖ ≤ Hmax) (hD : ∀ x, ‖scalarMomentum 2 h x‖ ≤ Dmax)
    (hF : ‖fieldEntryCLM (tiltedLayeredField (fun _ => d) B F 0) hA0 2 2‖ ≤ Fmax) :
    let q := 2*Real.pi*(m:ℝ)+k 1
    let w := 2*Real.pi*(r:ℝ)
    let δ := c*w+2*Real.pi*s
    |w*(2*q+w)| * ‖inner ℂ v (smoothL2Mul e he (characterL2Mul ![0,r,s] u))‖ ≤
      (2*L*Hmax+2*Real.sqrt ((E+L)/a0)*Fmax*(Dmax + |δ| * Hmax))*‖v‖*‖u‖ := by
  dsimp only
  let A := tiltedLayeredField (fun _ => d) B F c
  let A0 := tiltedLayeredField (fun _ => d) B F 0
  let k₁ := tiltedChannelPhase k c m
  let k₂ := tiltedChannelPhase k c (m+r)
  obtain ⟨U,f,hU,hf,hwU⟩ := compensatedShell_centeredGraph A hA a ha hell hAs k E L hL hu
  obtain ⟨V,g,hV,hg,hwV⟩ := compensatedShell_centeredGraph A hA a ha hell hAs k E L hL hv
  let U' := formGraphShift k k₁ U
  let V' := formGraphShift k k₂ V
  let f' := firstChannelL2Projection m f
  let g' := firstChannelL2Projection (m+r) g
  have hU' : formGraphValue k₁ U' = u := (formGraphValue_shift k k₁ U).trans hU
  have hV' : formGraphValue k₂ V' = v := (formGraphValue_shift k k₂ V).trans hV
  have hU'm : physicalFirstChannel m (formGraphValue k₁ U') := hU'.symm ▸ huc
  have hV'm : physicalFirstChannel (m+r) (formGraphValue k₂ V') := hV'.symm ▸ hvc
  have hf' : ‖f'‖ ≤ L*‖formGraphValue k₁ U'‖ := by
    rw [hU']
    exact (firstChannelL2Projection_norm_le _ _).trans hf
  have hg' : ‖g'‖ ≤ L*‖formGraphValue k₂ V'‖ := by
    rw [hV']
    exact (firstChannelL2Projection_norm_le _ _).trans hg
  have hwU' := tiltedChannel_shift_centeredWeakResidual d B F c hA0 m E U f (hU.symm ▸ huc) hwU
  have hwV' := tiltedChannel_shift_centeredWeakResidual d B F c hA0 (m+r) E V g (hV.symm ▸ hvc) hwV
  have hgU := compensatedShell_lastGradient A0 hA0 ha0 hell0 hEL U' f' hwU' hf'
  have hgV := compensatedShell_lastGradient A0 hA0 ha0 hell0 hEL V' g' hwV' hg'
  have hdiag (x : Cell) (i j : Fin 3) (hij : i ≠ j) : A0 x i j = 0 := by
    simp only [A0,zeroTilt_eq_diagonal]
    exact stationary_layered_diagonal B F d x i j hij
  have hPhase : k₂ 0 = k₁ 0 := rfl
  have hPair := compensatedEnvelope_residual_pairing_norm_le A0 hA0 hdiag h e hs he hfrac
    hstationary hPhase m r s E U' V' hU'm hV'm f' g' hwU' hwV'
    hL (Real.sqrt_nonneg _) hH hD hF hf' hg' hgU hgV
  dsimp only at hPair
  rw [hU',hV'] at hPair
  have hΔ :
      (2*Real.pi*((m+r:ℤ):ℝ)+k₂ 1)^2-(2*Real.pi*(m:ℝ)+k₁ 1)^2 =
        (2*Real.pi*(r:ℝ))*(2*(2*Real.pi*(m:ℝ)+k 1)+2*Real.pi*(r:ℝ)) := by
    simp [k₁,k₂,tiltedChannelPhase]
    ring
  have hδ : k₂ 2-k₁ 2+2*Real.pi*s = c*(2*Real.pi*(r:ℝ))+2*Real.pi*s := by
    simp [k₁,k₂,tiltedChannelPhase]
    ring
  rwa [hΔ,hδ] at hPair

end PeriodicAcoustic.Class45

