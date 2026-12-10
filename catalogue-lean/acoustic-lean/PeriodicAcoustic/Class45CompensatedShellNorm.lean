import PeriodicAcoustic.Class45CompensatedShellPairing
import PeriodicAcoustic.Class43FastOscillation

/-! Cauchy--Schwarz on the actual real-fibre shells bounds the
compensated hop with only first last-coordinate derivatives. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace ContDiff

namespace PeriodicAcoustic.Class45

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem scalarMomentum_conj_norm (h : Cell → ℂ) (hs : SmoothPeriodicScalar h)
    (j : Fin 3) (x : Cell) :
    ‖scalarMomentum j (fun y => conj (h y)) x‖ = ‖scalarMomentum j h x‖ := by
  let C := Complex.conjCLE.toContinuousLinearMap
  have hDeriv := (C.hasFDerivAt.comp_hasDerivAt 0 (hs.hasDerivAt_translate x j 0)).deriv
  change coordinateDeriv j (fun y => conj (h y)) x =
    conj (coordinateDeriv j h (x + coordinateShift j 0)) at hDeriv
  rw [coordinateShift_zero,add_zero] at hDeriv
  simp only [scalarMomentum,hDeriv,norm_mul,Complex.norm_conj]

private theorem apply_norm_le {T : CellL2 →L[ℂ] CellL2} {K : ℝ}
    (hT : ‖T‖ ≤ K) (g : CellL2) :
    ‖T g‖ ≤ K*‖g‖ :=
  (T.le_opNorm g).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))

set_option maxHeartbeats 1000000 in
/-- The last-character compensation adds only |δ|‖h‖∞ to the first
derivative in the weak shell-pairing estimate. -/
theorem compensatedEnvelope_residual_pairing_norm_le
    (A : Field) (hA : BoundedField A) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    (h e : Cell → ℂ) (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (A x 1 1 : ℂ)*h x = e x)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    {k l : Phase} (hphase : l 0 = k 0) (m r s : ℤ) (E : ℝ)
    (u : formGraph k) (v : formGraph l)
    (hu : physicalFirstChannel m (formGraphValue k u))
    (hv : physicalFirstChannel (m+r) (formGraphValue l v))
    (f g : CellL2)
    (hf : ∀ w : formGraph k, weakForm A (formGraphEquiv k w) (formGraphEquiv k u) =
      inner ℂ (formGraphValue k w) (f+(E : ℂ) • formGraphValue k u))
    (hg : ∀ w : formGraph l, weakForm A (formGraphEquiv l w) (formGraphEquiv l v) =
      inner ℂ (formGraphValue l w) (g+(E : ℂ) • formGraphValue l v))
    {L K Hmax Dmax Fmax : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hH : ∀ x, ‖h x‖ ≤ Hmax) (hD : ∀ x, ‖scalarMomentum 2 h x‖ ≤ Dmax)
    (hF : ‖fieldEntryCLM A hA 2 2‖ ≤ Fmax)
    (hfL : ‖f‖ ≤ L*‖formGraphValue k u‖) (hgL : ‖g‖ ≤ L*‖formGraphValue l v‖)
    (huK : ‖formGraphGrad k 2 u‖ ≤ K*‖formGraphValue k u‖)
    (hvK : ‖formGraphGrad l 2 v‖ ≤ K*‖formGraphValue l v‖) :
    let Δ := (2*Real.pi*((m+r:ℤ):ℝ)+l 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2
    let δ := l 2-k 2+2*Real.pi*s
    let C := characterL2Mul ![0,r,s]
    |Δ| * ‖inner ℂ (formGraphValue l v) (smoothL2Mul e he (C (formGraphValue k u)))‖ ≤
      (2*L*Hmax+2*K*Fmax*(Dmax + |δ| * Hmax))*‖formGraphValue l v‖*‖formGraphValue k u‖ := by
  dsimp only
  let δ := l 2-k 2+2*Real.pi*s
  let Ld := Dmax + |δ| * Hmax
  let M := smoothL2Mul h hs
  let R := compensatedEnvelopeRemainder h hs δ
  let hs' : SmoothPeriodicScalar (fun x => conj (h x)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hs
  let R' := compensatedEnvelopeRemainder (fun x => conj (h x)) hs' (-δ)
  let F := fieldEntryCLM A hA 2 2
  let U := formGraphValue k u
  let V := formGraphValue l v
  let C := characterL2Mul ![0,r,s]
  let C' := characterL2Mul ![0,-r,-s]
  have hH0 : 0 ≤ Hmax := (norm_nonneg _).trans (hH 0)
  have hD0 : 0 ≤ Dmax := (norm_nonneg _).trans (hD 0)
  have hLd : 0 ≤ Ld := by dsimp only [Ld]; positivity
  have hF0 : 0 ≤ Fmax := (norm_nonneg _).trans hF
  have hMn : ‖M‖ ≤ Hmax := smoothL2Mul_opNorm_le_of_pointwise h hs hH0 hH
  have hRn : ‖R‖ ≤ Ld := compensatedEnvelopeRemainder_norm_le h hs δ hH hD
  have hR'n : ‖R'‖ ≤ Ld := by
    simpa only [Ld,abs_neg] using compensatedEnvelopeRemainder_norm_le
      (fun x => conj (h x)) hs' (-δ)
      (fun x => by simpa only [Complex.norm_conj] using hH x)
      (fun x => by rw [scalarMomentum_conj_norm h hs]; exact hD x)
  have mU : ‖M (C U)‖ ≤ Hmax*‖U‖ := by
    simpa only [C,characterL2Mul_norm_eq] using apply_norm_le hMn (C U)
  have mf : ‖M (C f)‖ ≤ Hmax*(L*‖U‖) := by
    have hm : ‖M (C f)‖ ≤ Hmax*‖f‖ := by
      simpa only [C,characterL2Mul_norm_eq] using apply_norm_le hMn (C f)
    exact hm.trans (mul_le_mul_of_nonneg_left hfL hH0)
  have du : ‖F (R (C U))‖ ≤ Fmax*(Ld*‖U‖) := by
    have hd : ‖R (C U)‖ ≤ Ld*‖U‖ := by
      simpa only [C,characterL2Mul_norm_eq] using apply_norm_le hRn (C U)
    exact (apply_norm_le hF _).trans (mul_le_mul_of_nonneg_left hd hF0)
  have dv : ‖R' (C' V)‖ ≤ Ld*‖V‖ := by
    simpa only [C',characterL2Mul_norm_eq] using apply_norm_le hR'n (C' V)
  have fu : ‖F (formGraphGrad k 2 u)‖ ≤ Fmax*(K*‖U‖) :=
    (apply_norm_le hF _).trans (mul_le_mul_of_nonneg_left huK hF0)
  have hCross := congrArg norm (compensatedEnvelope_residual_cross A hA hdiag h e hs he hfrac
    hstationary hphase m r s E u v hu hv f g hf hg)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hCross
  rw [hCross]
  change ‖(inner ℂ g (M (C U)) - inner ℂ V (M (C f))) -
      (inner ℂ (formGraphGrad l 2 v) (F (R (C U))) -
        inner ℂ (R' (C' V)) (F (formGraphGrad k 2 u)))‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))
    ((norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))).trans ?_
  calc
    _ ≤ (L*‖V‖)*(Hmax*‖U‖) + ‖V‖*(Hmax*(L*‖U‖)) +
        ((K*‖V‖)*(Fmax*(Ld*‖U‖)) + (Ld*‖V‖)*(Fmax*(K*‖U‖))) :=
      add_le_add
        (add_le_add (mul_le_mul hgL mU (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left mf (norm_nonneg _)))
        (add_le_add (mul_le_mul hvK du (norm_nonneg _) (by positivity))
          (mul_le_mul dv fu (norm_nonneg _) (by positivity)))
    _ = _ := by ring

/-- Choose the form-domain graph vector and its centered shell residual. -/
theorem compensatedShell_centeredGraph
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
  have hvalue : formGraphValue k u = x := (congrArg FormVector.val hu).trans hv
  refine ⟨u,y-(E:ℂ) • x,hvalue,hR,fun w => ?_⟩
  rw [hu,hw (formGraphEquiv k w),hvalue,sub_add_cancel]
  rfl

/-- The centered weak residual controls the last covariant gradient. -/
theorem compensatedShell_lastGradient
    (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {k : Phase} {E L : ℝ} (hEL : 0 ≤ E+L) (u : formGraph k) (f : CellL2)
    (hweak : ∀ w : formGraph k, weakForm A (formGraphEquiv k w) (formGraphEquiv k u) =
      inner ℂ (formGraphValue k w) (f+(E : ℂ) • formGraphValue k u))
    (hf : ‖f‖ ≤ L*‖formGraphValue k u‖) :
    ‖formGraphGrad k 2 u‖ ≤ Real.sqrt ((E+L)/a)*‖formGraphValue k u‖ := by
  apply coordinateGrad_norm_le_of_rayleighCeiling hA ha hell hEL 2 (formGraphEquiv k u)
  let U := formGraphValue k u
  rw [hweak u]
  change (inner ℂ U (f+(E:ℂ) • U)).re ≤ (E+L)*‖U‖^2
  have hNorm : (inner ℂ U U).re = ‖U‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul,hNorm]
  have hUF : (inner ℂ U f).re ≤ ‖U‖*(L*‖U‖) :=
    ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
  nlinarith only [hUF]

/-- The compensated physical spectral shell pairing with the exact
phase mismatch and a first-order derivative budget. -/
theorem compensatedEnvelope_shell_pairing_norm_le
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hAs : ∀ x i j, A x i j = A x j i) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    (h e : Cell → ℂ) (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (A x 1 1 : ℂ)*h x = e x)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    {k l : Phase} (hphase : l 0 = k 0) (m r s : ℤ)
    (E : ℝ) {L : ℝ} (hL : 0 ≤ L) (hEL : 0 ≤ E+L)
    {u v : CellL2}
    (hu : u ∈ realFibreSpectralShell A hA a ha hell hAs k (E-L) (E+L))
    (hv : v ∈ realFibreSpectralShell A hA a ha hell hAs l (E-L) (E+L))
    (huc : physicalFirstChannel m u) (hvc : physicalFirstChannel (m+r) v)
    {Hmax Dmax Fmax : ℝ} (hH : ∀ x, ‖h x‖ ≤ Hmax) (hD : ∀ x, ‖scalarMomentum 2 h x‖ ≤ Dmax)
    (hF : ‖fieldEntryCLM A hA 2 2‖ ≤ Fmax) :
    let Δ := (2*Real.pi*((m+r:ℤ):ℝ)+l 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2
    let δ := l 2-k 2+2*Real.pi*s
    let C := characterL2Mul ![0,r,s]
    |Δ| * ‖inner ℂ v (smoothL2Mul e he (C u))‖ ≤
      (2*L*Hmax+2*Real.sqrt ((E+L)/a)*Fmax*(Dmax + |δ| * Hmax))*‖v‖*‖u‖ := by
  dsimp only
  obtain ⟨U,f,hU,hf,hwU⟩ := compensatedShell_centeredGraph A hA a ha hell hAs k E L hL hu
  obtain ⟨V,g,hV,hg,hwV⟩ := compensatedShell_centeredGraph A hA a ha hell hAs l E L hL hv
  have hf' := hU.symm ▸ hf
  have hg' := hV.symm ▸ hg
  have hGradU := compensatedShell_lastGradient A hA ha hell hEL U f hwU hf'
  have hGradV := compensatedShell_lastGradient A hA ha hell hEL V g hwV hg'
  have hBound := compensatedEnvelope_residual_pairing_norm_le A hA hdiag h e hs he hfrac
    hstationary hphase m r s E U V (hU.symm ▸ huc) (hV.symm ▸ hvc) f g hwU hwV
    hL (Real.sqrt_nonneg _) hH hD hF hf' hg' hGradU hGradV
  rwa [hU,hV] at hBound

end PeriodicAcoustic.Class45

