import PeriodicAcoustic.Class43ShiftedSectors
import PeriodicAcoustic.ScalarLimits

/-! The first-harmonic linked slope on each nonzero axial Fourier half. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace PeriodicAcoustic.Class35

open PeriodicAcoustic.Class43
attribute [local instance] circleHaarMeasureSpace

private theorem l2_ext {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private theorem continuous_transversePoint : Continuous transversePoint :=
  continuous_pi fun i => continuous_apply i.succ

/-- A single axial harmonic with arbitrary transverse amplitude and phase. -/
def firstHarmonicProfile (a : TransverseCell → ℝ) (β : TransverseCell → ℂ) (x : Cell) : ℝ :=
  a (transversePoint x)+2*(β (transversePoint x)*fourier 1 (x 0)).re

theorem firstHarmonicProfile_continuous {a : TransverseCell → ℝ} {β : TransverseCell → ℂ}
    (ha : Continuous a) (hβ : Continuous β) : Continuous (firstHarmonicProfile a β) := by
  have hf : Continuous fun x : Cell => fourier 1 (x 0) :=
    (fourier 1).continuous.comp (continuous_apply 0)
  exact (ha.comp continuous_transversePoint).add
    (continuous_const.mul (Complex.continuous_re.comp ((hβ.comp continuous_transversePoint).mul hf)))

private def envelopeLift (β : TransverseCell → ℂ) (hβ : Continuous β) : C(Cell,ℂ) :=
  ⟨β ∘ transversePoint,hβ.comp continuous_transversePoint⟩

private theorem axialInvariant_transverse (a : TransverseCell → ℝ) :
    AxiallyInvariant (fun x _ _ => a (transversePoint x)) := by
  apply axiallyInvariant_of_independent
  intro x y h
  have he : transversePoint x = transversePoint y := funext (fun j => h _ (Fin.succ_ne_zero j))
  simp [he]

private theorem envelopeMultiplier_commutes (β : TransverseCell → ℂ) (hβ : Continuous β)
    (r : ℤ) (f : CellL2) :
    continuousScalarL2Mul (envelopeLift β hβ) (axialL2Projection r f) =
      axialL2Projection r (continuousScalarL2Mul (envelopeLift β hβ) f) := by
  let ar := fun y => (β y).re
  let ai := fun y => (β y).im
  have hr : Continuous (ar ∘ transversePoint) := (Complex.continuous_re.comp hβ).comp continuous_transversePoint
  have hi : Continuous (ai ∘ transversePoint) := (Complex.continuous_im.comp hβ).comp continuous_transversePoint
  let R := axialProfileMultiplier (ar ∘ transversePoint) hr
  let I := axialProfileMultiplier (ai ∘ transversePoint) hi
  have he (g : CellL2) :
      continuousScalarL2Mul (envelopeLift β hβ) g = R g+Complex.I • I g := by
    apply Lp.ext
    filter_upwards [continuousScalarL2Mul_ae (envelopeLift β hβ) g,
      fieldEntryCLM_ae (fun x _ _ => ar (transversePoint x)) (continuous_boundedField (fun _ _ => hr)) 0 0 g,
      fieldEntryCLM_ae (fun x _ _ => ai (transversePoint x)) (continuous_boundedField (fun _ _ => hi)) 0 0 g,
      Lp.coeFn_add (R g) (Complex.I • I g),Lp.coeFn_smul Complex.I (I g)] with x hx hxr hxi hxa hxs
    rw [hx,hxa,Pi.add_apply,hxs,Pi.smul_apply,smul_eq_mul]
    change β (transversePoint x)*g x = _
    change R g x = ((ar (transversePoint x) : ℝ) : ℂ)*g x at hxr
    change I g x = ((ai (transversePoint x) : ℝ) : ℂ)*g x at hxi
    rw [hxr,hxi,← mul_assoc,← add_mul]
    congr 1
    dsimp [ar,ai]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  have hR := fieldEntryCLM_commutes_axial (fun x _ _ => ar (transversePoint x))
    (continuous_boundedField (fun _ _ => hr)) (axialInvariant_transverse ar) 0 0 r f
  have hI := fieldEntryCLM_commutes_axial (fun x _ _ => ai (transversePoint x))
    (continuous_boundedField (fun _ _ => hi)) (axialInvariant_transverse ai) 0 0 r f
  rw [he,he,map_add,map_smul]
  exact congrArg₂ (fun x y : CellL2 => x+Complex.I • y) hR hI

private theorem characterL2Mul_axial_projection (g : Index) (r : ℤ) (f : CellL2) :
    axialL2Projection r (characterL2Mul g f) =
      characterL2Mul g (axialL2Projection (r-g 0) f) := by
  apply l2_ext
  intro n
  rw [axialL2Projection_coeff,characterL2Mul_coeff,characterL2Mul_coeff,axialL2Projection_coeff]
  simp only [Pi.sub_apply,sub_left_inj]

private def axialLabel (j : ℤ) : Index := Pi.single 0 j

private def harmonicShift (β : TransverseCell → ℂ) (hβ : Continuous β) (j : ℤ) :
    CellL2 →L[ℂ] CellL2 :=
  (continuousScalarL2Mul (envelopeLift β hβ)).comp (characterL2Mul (axialLabel j))

private theorem harmonicShift_ae (β : TransverseCell → ℂ) (hβ : Continuous β) (j : ℤ) (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), harmonicShift β hβ j u x =
      (β (transversePoint x)*fourier j (x 0))*u x := by
  filter_upwards [continuousScalarL2Mul_ae (envelopeLift β hβ) (characterL2Mul (axialLabel j) u),
    characterL2Mul_ae (axialLabel j) u] with x hx hχ
  change continuousScalarL2Mul (envelopeLift β hβ) (characterL2Mul (axialLabel j) u) x = _
  rw [hx,hχ]
  change β (transversePoint x)*(mFourier (Pi.single 0 j) x*u x) = _
  have he : mFourier (Pi.single 0 j) x = fourier j (x 0) := by
    simp [mFourier,Fin.prod_univ_three]
  rw [he,mul_assoc]

private theorem harmonicShift_axial_projection (β : TransverseCell → ℂ) (hβ : Continuous β)
    (j r : ℤ) (f : CellL2) :
    axialL2Projection r (harmonicShift β hβ j f) =
      harmonicShift β hβ j (axialL2Projection (r-j) f) := by
  simp only [harmonicShift,ContinuousLinearMap.comp_apply]
  rw [← envelopeMultiplier_commutes β hβ,characterL2Mul_axial_projection]
  simp [axialLabel]

private def envelopeRealMultiplier (a : TransverseCell → ℝ) (ha : Continuous a) : CellL2 →L[ℂ] CellL2 :=
  axialProfileMultiplier (a ∘ transversePoint) (ha.comp continuous_transversePoint)

private theorem envelopeRealMultiplier_axial (a : TransverseCell → ℝ) (ha : Continuous a)
    (r : ℤ) (f : CellL2) :
    envelopeRealMultiplier a ha (axialL2Projection r f) =
      axialL2Projection r (envelopeRealMultiplier a ha f) :=
  fieldEntryCLM_commutes_axial _ _ (axialInvariant_transverse a) 0 0 r f

private theorem envelopeRealMultiplier_ae (a : TransverseCell → ℝ) (ha : Continuous a) (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), envelopeRealMultiplier a ha u x = (a (transversePoint x) : ℂ)*u x :=
  fieldEntryCLM_ae _ _ 0 0 u

private theorem harmonicShift_star (β : TransverseCell → ℂ) (hβ : Continuous β)
    (j : ℤ) (v u : CellL2) :
    inner ℂ v (harmonicShift (fun y => conj (β y)) (Complex.continuous_conj.comp hβ) (-j) u) =
      conj (inner ℂ u (harmonicShift β hβ j v)) := by
  rw [L2.inner_def,L2.inner_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards [harmonicShift_ae (fun y => conj (β y)) (Complex.continuous_conj.comp hβ) (-j) u,
    harmonicShift_ae β hβ j v] with x hx hy
  rw [hx,hy,fourier_neg]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_conj]
  ring

private theorem firstHarmonicMultiplier_decomposition (a : TransverseCell → ℝ) (ha : Continuous a)
    (β : TransverseCell → ℂ) (hβ : Continuous β) (u : CellL2) :
    axialProfileMultiplier (firstHarmonicProfile a β) (firstHarmonicProfile_continuous ha hβ) u =
      envelopeRealMultiplier a ha u+harmonicShift β hβ 1 u+
        harmonicShift (fun y => conj (β y)) (Complex.continuous_conj.comp hβ) (-1) u := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae (fun x _ _ => firstHarmonicProfile a β x)
      (continuous_boundedField (fun _ _ => firstHarmonicProfile_continuous ha hβ)) 0 0 u,
    envelopeRealMultiplier_ae a ha u,harmonicShift_ae β hβ 1 u,
    harmonicShift_ae (fun y => conj (β y)) (Complex.continuous_conj.comp hβ) (-1) u,
    Lp.coeFn_add (envelopeRealMultiplier a ha u) (harmonicShift β hβ 1 u),
    Lp.coeFn_add (envelopeRealMultiplier a ha u+harmonicShift β hβ 1 u)
      (harmonicShift (fun y => conj (β y)) (Complex.continuous_conj.comp hβ) (-1) u)] with x hx hax hpx hnx hsum hsum'
  change axialProfileMultiplier (firstHarmonicProfile a β) (firstHarmonicProfile_continuous ha hβ) u x =
    (firstHarmonicProfile a β x : ℂ)*u x at hx
  rw [hx,hsum',Pi.add_apply,hsum,Pi.add_apply,hax,hpx,hnx]
  rw [fourier_neg]
  let z := β (transversePoint x)*fourier 1 (x 0)
  have hz : ((2*z.re : ℝ) : ℂ) = z+conj z := by
    apply Complex.ext
    · simp
      ring
    · simp
  simp only [firstHarmonicProfile,Complex.ofReal_add]
  rw [hz]
  simp only [z,map_mul]
  ring

/-- A transverse envelope can have arbitrary transverse Fourier support.
The literal profile still uses only the three axial displacements. -/
theorem firstHarmonicProfile_fourier_support
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (g : Index) (hm : g 0 ≠ -1) (hz : g 0 ≠ 0) (hp : g 0 ≠ 1) :
    axialProfileCoeff (firstHarmonicProfile a β) g = 0 := by
  let f := mFourierBasis (d := Fin 3) (0 : Index)
  let T := axialProfileMultiplier (firstHarmonicProfile a β) (firstHarmonicProfile_continuous ha hβ)
  have hP (r : ℤ) (hr : r ≠ 0) : axialL2Projection r f = 0 := by
    apply l2_ext
    intro n
    rw [axialL2Projection_coeff,← coefficientCLM_apply n (0 : CellL2),map_zero]
    by_cases hn : n 0 = r
    · have hn₀ : n ≠ 0 := fun he => hr (hn.symm.trans (congrFun he 0))
      rw [ite_eq_left hn]
      change mFourierCoeff (mFourierBasis (d := Fin 3) (0 : Index)) n = 0
      rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_eq_of_ne hn₀]
    · rw [ite_eq_right hn]
  have hzero : axialL2Projection (g 0) (T f) = 0 := by
    dsimp only [T]
    rw [firstHarmonicMultiplier_decomposition a ha β hβ f,map_add,map_add,
      ← envelopeRealMultiplier_axial a ha,harmonicShift_axial_projection β hβ,
      harmonicShift_axial_projection (fun y => conj (β y)) (Complex.continuous_conj.comp hβ),
      hP (g 0) hz,hP (g 0-1) (sub_ne_zero.mpr hp),hP (g 0-(-1)) (sub_ne_zero.mpr hm)]
    simp only [map_zero,add_zero]
  have hF : mFourierCoeff (T f) g = 0 := by
    have hh := axialL2Projection_coeff (g 0) (T f) g
    rw [hzero,← coefficientCLM_apply g (0 : CellL2),map_zero,ite_eq_left rfl] at hh
    exact hh.symm
  have hcoeff : mFourierCoeff (T f) g = axialProfileCoeff (firstHarmonicProfile a β) g := by
    unfold axialProfileCoeff mFourierCoeff
    apply integral_congr_ae
    filter_upwards [fieldEntryCLM_ae (fun x _ _ => firstHarmonicProfile a β x)
      (continuous_boundedField (fun _ _ => firstHarmonicProfile_continuous ha hβ)) 0 0 f,
      coeFn_mFourierLp (d := Fin 3) 2 (0 : Index)] with x hTx hfx
    change T f x = (firstHarmonicProfile a β x : ℂ)*f x at hTx
    have hf : f x = 1 := by
      change mFourierBasis (d := Fin 3) (0 : Index) x = 1
      rw [coe_mFourierBasis,hfx]
      simp [mFourier_zero]
    rw [hTx,hf,mul_one]
  exact hcoeff.symm.trans hF

private theorem envelopeReal_inner_star (a : TransverseCell → ℝ) (ha : Continuous a)
    (v u : CellL2) :
    inner ℂ v (envelopeRealMultiplier a ha u) = conj (inner ℂ u (envelopeRealMultiplier a ha v)) := by
  rw [L2.inner_def,L2.inner_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards [envelopeRealMultiplier_ae a ha u,envelopeRealMultiplier_ae a ha v] with x hx hy
  rw [hx,hy]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_conj,Complex.conj_ofReal]
  ring

private theorem envelopeReal_inner_integral (a : TransverseCell → ℝ) (ha : Continuous a) (f : CellL2) :
    Integrable (fun x => a (transversePoint x)*‖f x‖^2) ∧
    (inner ℂ f (envelopeRealMultiplier a ha f)).re = ∫ x, a (transversePoint x)*‖f x‖^2 := by
  let W := envelopeRealMultiplier a ha
  have hi : Integrable (fun x => inner ℂ (f x) ((a (transversePoint x) : ℂ)*f x)) := by
    apply (L2.integrable_inner (𝕜 := ℂ) f (W f)).congr
    filter_upwards [envelopeRealMultiplier_ae a ha f] with x hx
    rw [show W f x = _ from hx]
  have he (x : Cell) : (inner ℂ (f x) ((a (transversePoint x) : ℂ)*f x)).re =
      a (transversePoint x)*‖f x‖^2 := by
    rw [← smul_eq_mul,inner_smul_right]
    change ((a (transversePoint x) : ℂ)*inner ℂ (f x) (f x)).re = _
    rw [Complex.re_ofReal_mul]
    change a (transversePoint x)*RCLike.re (inner ℂ (f x) (f x)) = _
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
  refine ⟨hi.re.congr (Eventually.of_forall he), ?_⟩
  have h := L2.inner_def (𝕜 := ℂ) f (W f)
  change (inner ℂ f (W f)).re = _
  rw [h]
  have heq : ∫ x, inner ℂ (f x) (W f x) = ∫ x, inner ℂ (f x) ((a (transversePoint x) : ℂ)*f x) := by
    apply integral_congr_ae
    filter_upwards [envelopeRealMultiplier_ae a ha f] with x hx
    rw [show W f x = _ from hx]
  rw [heq]
  change RCLike.re (∫ x, inner ℂ (f x) ((a (transversePoint x) : ℂ)*f x)) = _
  rw [← integral_re hi]
  exact integral_congr_ae (Eventually.of_forall he)

private def envelopeMass (a : TransverseCell → ℝ) (ha : Continuous a) (f : CellL2) : ℝ :=
  (inner ℂ f (envelopeRealMultiplier a ha f)).re

private theorem envelopeMass_nonneg (a : TransverseCell → ℝ) (ha : Continuous a)
    (ha₀ : ∀ y, 0 ≤ a y) (f : CellL2) : 0 ≤ envelopeMass a ha f := by
  unfold envelopeMass
  rw [(envelopeReal_inner_integral a ha f).2]
  exact integral_nonneg fun x => mul_nonneg (ha₀ _) (sq_nonneg _)

private theorem envelopeMass_le (a : TransverseCell → ℝ) (ha : Continuous a) (f : CellL2) :
    envelopeMass a ha f ≤ ‖envelopeRealMultiplier a ha‖*‖f‖^2 := by
  let A := envelopeRealMultiplier a ha
  change (inner ℂ f (A f)).re ≤ _
  calc
    _ ≤ ‖inner ℂ f (A f)‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖f‖*‖A f‖ := norm_inner_le_norm _ _
    _ ≤ ‖f‖*(‖A‖*‖f‖) := mul_le_mul_of_nonneg_left (A.le_opNorm f) (norm_nonneg _)
    _ = _ := by ring

private theorem contrast_envelopeMass (a : TransverseCell → ℝ) (ha : Continuous a)
    (β : TransverseCell → ℂ) (hβ : Continuous β) {ε : ℝ}
    (hε : ∀ y, ε ≤ a y-2*‖β y‖) (f : CellL2) :
    ε*‖f‖^2 ≤ envelopeMass a ha f-2*envelopeMass (fun y => ‖β y‖) hβ.norm f := by
  obtain ⟨hA,heA⟩ := envelopeReal_inner_integral a ha f
  obtain ⟨hB,heB⟩ := envelopeReal_inner_integral (fun y => ‖β y‖) hβ.norm f
  have hnorm : ∫ x, ‖f x‖^2 = ‖f‖^2 := (mass_fourierCoeff _).symm.trans (mass_eq_norm _)
  have hf : Integrable (fun x => ‖f x‖^2) := (Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)
  unfold envelopeMass
  rw [heA,heB,← hnorm,← integral_const_mul,← integral_const_mul,← integral_sub hA (hB.const_mul _)]
  apply integral_mono (hf.const_mul _) (hA.sub (hB.const_mul _))
  intro x
  have hh := mul_le_mul_of_nonneg_right (hε (transversePoint x)) (sq_nonneg ‖f x‖)
  change ε*‖f x‖^2 ≤ a (transversePoint x)*‖f x‖^2-2*(‖β (transversePoint x)‖*‖f x‖^2)
  linarith only [hh]

private theorem harmonicShift_pairing_abs (β : TransverseCell → ℂ) (hβ : Continuous β)
    (j : ℤ) (v u : CellL2) :
    2*|(inner ℂ v (harmonicShift β hβ j u)).re| ≤
      envelopeMass (fun y => ‖β y‖) hβ.norm v+envelopeMass (fun y => ‖β y‖) hβ.norm u := by
  let W := harmonicShift β hβ j
  let F := fun x : Cell => inner ℂ (v x) (W u x)
  have hFi : Integrable F := L2.integrable_inner (𝕜 := ℂ) v (W u)
  obtain ⟨hV,hVe⟩ := envelopeReal_inner_integral (fun y => ‖β y‖) hβ.norm v
  obtain ⟨hU,hUe⟩ := envelopeReal_inner_integral (fun y => ‖β y‖) hβ.norm u
  unfold envelopeMass
  rw [hVe,hUe,← integral_add hV hU]
  change 2*|(inner ℂ v (W u)).re| ≤ _
  rw [L2.inner_def]
  change 2*|RCLike.re (∫ x, F x)| ≤ _
  rw [← integral_re hFi]
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (by norm_num)).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae (hFi.re.abs.const_mul _) (hV.add hU)
  filter_upwards [harmonicShift_ae β hβ j u] with x hx
  have hχ : ‖fourier j (x 0)‖ = 1 := by simp [fourier_apply]
  have hpoint : |(F x).re| ≤ ‖β (transversePoint x)‖*(‖v x‖*‖u x‖) := calc
    _ ≤ ‖F x‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v x‖*‖W u x‖ := norm_inner_le_norm _ _
    _ = _ := by
      rw [show W u x = _ from hx,norm_mul,norm_mul,hχ,mul_one]
      ring
  have hterm : 2*(‖v x‖*‖u x‖) ≤ ‖v x‖^2+‖u x‖^2 := by
    nlinarith only [sq_nonneg (‖v x‖-‖u x‖)]
  change 2*|(F x).re| ≤ ‖β (transversePoint x)‖*‖v x‖^2 + ‖β (transversePoint x)‖*‖u x‖^2
  have hbound := mul_le_mul_of_nonneg_left hterm (norm_nonneg (β (transversePoint x)))
  linarith only [hpoint,hbound]

/-- The linked derivative is twice the real part of one diagonal
interaction and the two ways of placing the axial derivative on
a first-harmonic interaction. -/
theorem firstHarmonicDerivative_pairing (a : TransverseCell → ℝ) (ha : Continuous a)
    (β : TransverseCell → ℂ) (hβ : Continuous β) (u : formGraph 0) :
    let f := formGraphValue 0 u
    let g := formGraphGrad 0 0 u
    let A := envelopeRealMultiplier a ha
    let S := harmonicShift β hβ 1
    (inner ℂ u (axialProfileDerivative (firstHarmonicProfile a β)
      (firstHarmonicProfile_continuous ha hβ) u)).re =
      2*((inner ℂ g (A f)).re+(inner ℂ g (S f)).re+(inner ℂ f (S g)).re) := by
  dsimp only
  simp only [axialProfileDerivative,add_apply,ContinuousLinearMap.comp_apply,inner_add_right,
    ContinuousLinearMap.adjoint_inner_right,Complex.add_re]
  rw [firstHarmonicMultiplier_decomposition a ha β hβ (formGraphValue 0 u),
    firstHarmonicMultiplier_decomposition a ha β hβ (formGraphGrad 0 0 u)]
  simp only [inner_add_right,Complex.add_re]
  rw [envelopeReal_inner_star a ha (formGraphValue 0 u) (formGraphGrad 0 0 u),
    harmonicShift_star β hβ 1 (formGraphGrad 0 0 u) (formGraphValue 0 u),
    harmonicShift_star β hβ 1 (formGraphValue 0 u) (formGraphGrad 0 0 u)]
  simp only [Complex.conj_re]
  ring

private def labelMomentum (r : ℤ) : ℝ := 2*Real.pi*r

private theorem axialL2Projection_first_grad (r : ℤ) (u : formGraph 0) :
    axialL2Projection r (formGraphGrad 0 0 u) =
      (labelMomentum r : ℂ) • axialL2Projection r (formGraphValue 0 u) := by
  have h := axialProjection_first_grad 0 r u
  rw [axialProjection_grad,axialProjection_value] at h
  simpa [labelMomentum] using h

private theorem firstHarmonicSlope_hasSum (a : TransverseCell → ℝ) (ha : Continuous a)
    (β : TransverseCell → ℂ) (hβ : Continuous β) (u : formGraph 0) :
    let f r := axialL2Projection r (formGraphValue 0 u)
    let C r := (inner ℂ (f r) (harmonicShift β hβ 1 (f (r-1)))).re
    HasSum (fun r : ℤ => 2*labelMomentum r*envelopeMass a ha (f r) +
      2*(labelMomentum r+labelMomentum (r-1))*C r)
      (inner ℂ u (axialProfileDerivative (firstHarmonicProfile a β)
        (firstHarmonicProfile_continuous ha hβ) u)).re := by
  let f := formGraphValue 0 u
  let g := formGraphGrad 0 0 u
  let A := envelopeRealMultiplier a ha
  let S := harmonicShift β hβ 1
  have hD := Complex.hasSum_re (axialL2Projection_operator_inner_hasSum A (envelopeRealMultiplier_axial a ha) g f)
  have hL := Complex.hasSum_re (axialL2Projection_inner_hasSum g (S f))
  have hR := Complex.hasSum_re (axialL2Projection_inner_hasSum f (S g))
  simp only [S,harmonicShift_axial_projection] at hL hR
  rw [firstHarmonicDerivative_pairing]
  refine (((hD.add hL).add hR).mul_left 2).congr_fun ?_
  intro r
  dsimp only
  change _ = 2*((inner ℂ (axialL2Projection r g) (A (axialL2Projection r f))).re +
    (inner ℂ (axialL2Projection r g) (S (axialL2Projection (r-1) f))).re +
    (inner ℂ (axialL2Projection r f) (S (axialL2Projection (r-1) g))).re)
  rw [axialL2Projection_first_grad r u,axialL2Projection_first_grad (r-1) u]
  simp only [inner_smul_left,map_smul,inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul,envelopeMass]
  ring

/-- All nonzero value Fourier coefficients lie on the indicated axial half. -/
def SignedAxialSupport (σ : ℝ) (u : formGraph 0) : Prop :=
  ∀ n : Index, σ*(n 0 : ℝ) ≤ 0 → mFourierCoeff (formGraphValue 0 u) n = 0

theorem signedAxialSupport_one_iff (u : formGraph 0) :
    SignedAxialSupport 1 u ↔ ∀ n : Index, n 0 ≤ 0 → mFourierCoeff (formGraphValue 0 u) n = 0 := by
  unfold SignedAxialSupport
  simp only [one_mul,Int.cast_nonpos]

theorem signedAxialSupport_neg_one_iff (u : formGraph 0) :
    SignedAxialSupport (-1) u ↔ ∀ n : Index, 0 ≤ n 0 → mFourierCoeff (formGraphValue 0 u) n = 0 := by
  unfold SignedAxialSupport
  simp only [neg_one_mul,neg_nonpos]
  constructor <;> intro h n hn <;> exact h n (by exact_mod_cast hn)

theorem SignedAxialSupport.axialL2Projection_eq_zero {σ : ℝ} {u : formGraph 0}
    (hu : SignedAxialSupport σ u) (r : ℤ) (hr : σ*(r : ℝ) ≤ 0) :
    axialL2Projection r (formGraphValue 0 u) = 0 := by
  apply l2_ext
  intro n
  rw [axialL2Projection_coeff,← coefficientCLM_apply n (0 : CellL2),map_zero]
  by_cases h : n 0 = r
  · rw [ite_eq_left h]
    exact hu n (by rwa [h])
  · rw [ite_eq_right h]

/-- Quadratic form of the absolute axial derivative on the full graph. -/
def absoluteAxialMomentumMass (u : formGraph 0) : ℝ :=
  ∑' r : ℤ, |labelMomentum r| * ‖axialL2Projection r (formGraphValue 0 u)‖^2

private theorem absoluteAxialMomentumMass_summable (u : formGraph 0) :
    Summable (fun r : ℤ => |labelMomentum r| * ‖axialL2Projection r (formGraphValue 0 u)‖^2) := by
  let f := formGraphValue 0 u
  let g := formGraphGrad 0 0 u
  have hf := (axialL2Projection_norm_hasSum f).summable
  have hg := (axialL2Projection_norm_hasSum g).summable
  apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) _ (hg.add hf)
  intro r
  change |labelMomentum r| * ‖axialL2Projection r f‖^2 ≤ ‖axialL2Projection r g‖^2+‖axialL2Projection r f‖^2
  rw [axialL2Projection_first_grad r u,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  have hb : |labelMomentum r| ≤ (labelMomentum r)^2+1 := by
    nlinarith only [sq_nonneg (|labelMomentum r|-1),sq_nonneg (labelMomentum r),sq_abs (labelMomentum r)]
  have h := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖axialL2Projection r f‖)
  linarith only [h]

private theorem weightedEnvelopeMass_summable (a : TransverseCell → ℝ) (ha : Continuous a)
    (ha₀ : ∀ y, 0 ≤ a y) (u : formGraph 0) (w : ℤ → ℝ) {M N : ℝ}
    (hw₀ : ∀ r, 0 ≤ w r) (hw : ∀ r, w r ≤ M*|labelMomentum r|+N) :
    Summable (fun r => w r*envelopeMass a ha (axialL2Projection r (formGraphValue 0 u))) := by
  let f := formGraphValue 0 u
  let A := envelopeRealMultiplier a ha
  have hP := (absoluteAxialMomentumMass_summable u).mul_left M
  have hF := (axialL2Projection_norm_hasSum f).summable.mul_left N
  apply Summable.of_nonneg_of_le (fun r => mul_nonneg (hw₀ r) (envelopeMass_nonneg a ha ha₀ _)) _
    ((hP.add hF).mul_left ‖A‖)
  intro r
  let X := axialL2Projection r f
  change w r*envelopeMass a ha X ≤ ‖A‖*(M*(|labelMomentum r| * ‖X‖^2)+N*‖X‖^2)
  calc
    _ ≤ w r*(‖A‖*‖X‖^2) := mul_le_mul_of_nonneg_left (envelopeMass_le a ha X) (hw₀ r)
    _ ≤ (M*|labelMomentum r|+N)*(‖A‖*‖X‖^2) := mul_le_mul_of_nonneg_right (hw r) (by positivity)
    _ = _ := by ring

private def adjacentWeight (r : ℤ) : ℝ := |labelMomentum r|+|labelMomentum (r-1)|

private theorem adjacentWeight_nonneg (r : ℤ) : 0 ≤ adjacentWeight r :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem adjacentWeight_le (r : ℤ) :
    adjacentWeight r ≤ 2*|labelMomentum r|+2*Real.pi := by
  have hp : labelMomentum (r-1) = labelMomentum r-(2*Real.pi) := by
    simp only [labelMomentum,Int.cast_sub,Int.cast_one]; ring
  have h := abs_add_le (labelMomentum r) (-(2*Real.pi))
  rw [← sub_eq_add_neg,← hp,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)] at h
  unfold adjacentWeight
  linarith only [h]

private theorem adjacentWeight_next_le (r : ℤ) :
    adjacentWeight (r+1) ≤ 2*|labelMomentum r|+2*Real.pi := by
  have hp : labelMomentum (r+1) = labelMomentum r+2*Real.pi := by
    simp only [labelMomentum,Int.cast_add,Int.cast_one]; ring
  have h := abs_add_le (labelMomentum r) (2*Real.pi)
  rw [← hp,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)] at h
  unfold adjacentWeight
  rw [add_sub_cancel_right]
  linarith only [h]

private theorem adjacentWeight_sum (r : ℤ) (hr : r ≠ 0) :
    adjacentWeight r+adjacentWeight (r+1) = 4*|labelMomentum r| := by
  unfold adjacentWeight
  rw [add_sub_cancel_right]
  by_cases h : 0 < r
  · have hn : ∀ j : ℤ, 0 ≤ j → 0 ≤ labelMomentum j := fun j hj =>
      mul_nonneg (by positivity) (by exact_mod_cast hj)
    rw [abs_of_nonneg (hn r (by omega)),abs_of_nonneg (hn (r-1) (by omega)),
      abs_of_nonneg (hn (r+1) (by omega))]
    simp only [labelMomentum,Int.cast_sub,Int.cast_add,Int.cast_one]
    ring
  · have hn : ∀ j : ℤ, j ≤ 0 → labelMomentum j ≤ 0 := fun j hj =>
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast hj)
    rw [abs_of_nonpos (hn r (by omega)),abs_of_nonpos (hn (r-1) (by omega)),
      abs_of_nonpos (hn (r+1) (by omega))]
    simp only [labelMomentum,Int.cast_sub,Int.cast_add,Int.cast_one]
    ring

/-- The Class 35 bound on either nonzero axial half. A variable envelope
is estimated before integrating, so the margin is the pointwise
difference `a - 2 * ‖β‖`. -/
theorem firstHarmonicDerivative_signed_bound
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    {ε σ : ℝ} (hε₀ : 0 ≤ ε) (hε : ∀ y, ε ≤ a y-2*‖β y‖)
    (hσ : σ = 1 ∨ σ = -1) (u : formGraph 0) (hu : SignedAxialSupport σ u) :
    2*ε*absoluteAxialMomentumMass u ≤ σ*(inner ℂ u (axialProfileDerivative (firstHarmonicProfile a β)
      (firstHarmonicProfile_continuous ha hβ) u)).re := by
  let f := fun r => axialL2Projection r (formGraphValue 0 u)
  let A := fun r => envelopeMass a ha (f r)
  let B := fun r => envelopeMass (fun y => ‖β y‖) hβ.norm (f r)
  let C := fun r => (inner ℂ (f r) (harmonicShift β hβ 1 (f (r-1)))).re
  let w := adjacentWeight
  let p := labelMomentum
  let Z := fun r => 2*p r*A r+2*(p r+p (r-1))*C r
  have ha₀ (y : TransverseCell) : 0 ≤ a y := by linarith only [hε y,hε₀,norm_nonneg (β y)]
  have hB₀ (r : ℤ) : 0 ≤ B r := envelopeMass_nonneg _ hβ.norm (fun _ => norm_nonneg _) _
  have hAbs (r : ℤ) : σ*p r*A r = |p r| * A r := by
    by_cases hr : σ*(r : ℝ) ≤ 0
    · have hz : f r = 0 := hu.axialL2Projection_eq_zero r hr
      simp [A,hz,envelopeMass]
    · have hpσ : 0 ≤ σ*p r := by
        have h := mul_nonneg (show 0 ≤ 2*Real.pi by positivity) (le_of_lt (lt_of_not_ge hr))
        dsimp [p,labelMomentum]
        linarith only [h]
      have hh : σ*p r = |p r| := by
        rcases hσ with rfl | rfl
        · rw [one_mul] at hpσ ⊢
          rw [abs_of_nonneg hpσ]
        · rw [neg_one_mul] at hpσ ⊢
          rw [abs_of_nonpos (by linarith only [hpσ])]
      rw [hh]
  have hA := weightedEnvelopeMass_summable a ha ha₀ u (fun r => |p r|)
    (M := 1) (N := 0) (fun _ => abs_nonneg _) (by simp [p])
  have hBp := weightedEnvelopeMass_summable (fun y => ‖β y‖) hβ.norm (fun _ => norm_nonneg _) u
    (fun r => |p r|) (M := 1) (N := 0) (fun _ => abs_nonneg _) (by simp [p])
  have hBw := weightedEnvelopeMass_summable (fun y => ‖β y‖) hβ.norm (fun _ => norm_nonneg _) u
    w (M := 2) (N := 2*Real.pi) adjacentWeight_nonneg adjacentWeight_le
  have hBn := weightedEnvelopeMass_summable (fun y => ‖β y‖) hβ.norm (fun _ => norm_nonneg _) u
    (fun r => w (r+1)) (M := 2) (N := 2*Real.pi)
    (fun r => adjacentWeight_nonneg (r+1)) adjacentWeight_next_le
  have hBt : HasSum (fun r : ℤ => w r*B (r-1)) (∑' r : ℤ, w (r+1)*B r) := by
    simpa [Function.comp_def,sub_eq_add_neg] using
      ((Equiv.addRight (-1 : ℤ)).hasSum_iff.mpr hBn.hasSum)
  have hsumW : (∑' r : ℤ, w r*B r)+(∑' r : ℤ, w (r+1)*B r) = 4*(∑' r : ℤ, |p r| * B r) := by
    apply (hBw.hasSum.add hBn.hasSum).unique
    apply (hBp.hasSum.mul_left 4).congr_fun
    intro r
    by_cases hr : r = 0
    · subst r
      have hz := hu.axialL2Projection_eq_zero 0 (by simp)
      simp [hz,envelopeMass]
    · change w r*B r+w (r+1)*B r = 4*(|p r| * B r)
      rw [← add_mul,adjacentWeight_sum r hr]
      ring
  have hLoss : HasSum (fun r : ℤ => w r*(B r+B (r-1))) (4*(∑' r : ℤ, |p r| * B r)) := by
    rw [← hsumW]
    refine (hBw.hasSum.add hBt).congr_fun ?_
    intro r
    ring
  have hSlope := (firstHarmonicSlope_hasSum a ha β hβ u).mul_left σ
  have hEdge (r : ℤ) : 2*(|p r| * A r) ≤ σ*Z r+w r*(B r+B (r-1)) := by
    have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hh := harmonicShift_pairing_abs β hβ 1 (f r) (f (r-1))
    have habs : |σ*2*(p r+p (r-1))*C r| ≤ w r*(B r+B (r-1)) := calc
      _ = |p r+p (r-1)| * (2*|C r|) := by rw [abs_mul,abs_mul,abs_mul,hσ',abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; ring
      _ ≤ |p r+p (r-1)| * (B r+B (r-1)) := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (abs_add_le _ _) (add_nonneg (hB₀ r) (hB₀ (r-1)))
    have hneg := neg_le_neg ((neg_le_abs _).trans habs)
    dsimp [Z]
    linarith only [hneg,hAbs r]
  have hlin := hasSum_le hEdge (hA.hasSum.mul_left 2) (hSlope.add hLoss)
  have hBase := (absoluteAxialMomentumMass_summable u).hasSum.mul_left (2*ε)
  have hAB := (hA.hasSum.mul_left 2).sub (hBp.hasSum.mul_left 4)
  have hpoint (r : ℤ) : (2*ε)*(|p r| * ‖f r‖^2) ≤ 2*(|p r| * A r)-4*(|p r| * B r) := by
    have hh := contrast_envelopeMass a ha β hβ hε (f r)
    have H := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*|p r| from by positivity)
    linarith only [H]
  have hmain := hasSum_le hpoint hBase hAB
  unfold absoluteAxialMomentumMass
  linarith only [hmain,hlin]

/-- On either nonzero half, the first axial frequency gives a uniform
physical mass bound for the absolute axial momentum form. -/
theorem absoluteAxialMomentumMass_lower {σ : ℝ} {u : formGraph 0} (hu : SignedAxialSupport σ u) :
    (2*Real.pi)*‖formGraphValue 0 u‖^2 ≤ absoluteAxialMomentumMass u := by
  let f := formGraphValue 0 u
  have hmass := (axialL2Projection_norm_hasSum f).mul_left (2*Real.pi)
  have hweighted := (absoluteAxialMomentumMass_summable u).hasSum
  apply hasSum_le ?_ hmass hweighted
  intro r
  by_cases h0 : r = 0
  · subst r
    have hz := hu.axialL2Projection_eq_zero 0 (by simp)
    simp [f,hz]
  · have hr : (1 : ℤ) ≤ |r| := by have := abs_pos.mpr h0; omega
    have hr' : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast hr
    have hh : 2*Real.pi ≤ |labelMomentum r| := by
      unfold labelMomentum
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ 2*Real.pi)
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

/-- Pointwise strict contrast on the compact transverse torus gives
the positive uniform margin used in the signed comparison. -/
theorem firstHarmonic_contrast_margin
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (h : ∀ y, 2*‖β y‖ < a y) : ∃ ε : ℝ, 0 < ε ∧ ∀ y, ε ≤ a y-2*‖β y‖ := by
  let d := fun y => a y-2*‖β y‖
  have hd : Continuous d := ha.sub (continuous_const.mul hβ.norm)
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set TransverseCell).Nonempty) hd.continuousOn
  exact ⟨d y,sub_pos.mpr (h y),fun x => hy (Set.mem_univ x)⟩

/-- The first-harmonic derivative is strictly signed on any nonzero
Sobolev vector supported on a single axial half. -/
theorem firstHarmonicDerivative_strict_signed
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (h : ∀ y, 2*‖β y‖ < a y) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {u : formGraph 0} (hu : SignedAxialSupport σ u) (hu₀ : u ≠ 0) :
    0 < σ*(inner ℂ u (axialProfileDerivative (firstHarmonicProfile a β)
      (firstHarmonicProfile_continuous ha hβ) u)).re := by
  obtain ⟨ε,hε,hm⟩ := firstHarmonic_contrast_margin a ha β hβ h
  have hf : formGraphValue 0 u ≠ 0 := fun hz => hu₀ (formGraph_zero_of_value_zero 0 u hz)
  have hpos : 0 < (2*Real.pi)*‖formGraphValue 0 u‖^2 :=
    mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hf))
  have hA := hpos.trans_le (absoluteAxialMomentumMass_lower hu)
  exact (mul_pos (by positivity : 0 < 2*ε) hA).trans_le
    (firstHarmonicDerivative_signed_bound a ha β hβ hε.le hm hσ u hu)

private theorem shiftPairing_zero_of_separated (T : CellL2 →L[ℂ] CellL2)
    (j : ℤ) (v u : CellL2) (hT : ∀ r, axialL2Projection r (T u) = T (axialL2Projection (r-j) u))
    (h : ∀ r, axialL2Projection r v = 0 ∨ axialL2Projection (r-j) u = 0) :
    inner ℂ v (T u) = 0 := by
  have hs := axialL2Projection_inner_hasSum v (T u)
  have hS : HasSum (fun _ : ℤ => (0 : ℂ)) (inner ℂ v (T u)) := by
    apply hs.congr_fun
    intro r
    rw [hT r]
    rcases h r with hv | hu
    · rw [hv,inner_zero_left]
    · rw [hu,map_zero,inner_zero_right]
  simpa using hS.tsum_eq.symm

/-- The derivative has no matrix block between opposite nonzero axial
signs. The one-step harmonic shifts cannot bridge their two-label gap. -/
theorem firstHarmonicDerivative_opposite_pairing_zero
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {v u : formGraph 0}
    (hv : SignedAxialSupport σ v) (hu : SignedAxialSupport (-σ) u) :
    inner ℂ v (axialProfileDerivative (firstHarmonicProfile a β)
      (firstHarmonicProfile_continuous ha hβ) u) = 0 := by
  have hsign (j r : ℤ) (hj : -1 ≤ j ∧ j ≤ 1) :
      σ*(r : ℝ) ≤ 0 ∨ (-σ)*((r-j : ℤ) : ℝ) ≤ 0 := by
    by_cases hr : σ*(r : ℝ) ≤ 0
    · exact Or.inl hr
    · right
      rcases hσ with rfl | rfl
      · rw [one_mul] at hr
        have hr' : 0 < r := by exact_mod_cast lt_of_not_ge hr
        have h := show 0 ≤ r-j by omega
        rw [neg_one_mul,neg_nonpos]
        exact_mod_cast h
      · rw [neg_one_mul] at hr
        have hr' : r < 0 := by exact_mod_cast (show (r : ℝ) < 0 by linarith)
        have h := show r-j ≤ 0 by omega
        simp only [neg_neg,one_mul]
        exact_mod_cast h
  have hv₁ (r : ℤ) (hr : σ*(r : ℝ) ≤ 0) :
      axialL2Projection r (formGraphGrad 0 0 v) = 0 := by
    rw [axialL2Projection_first_grad, hv.axialL2Projection_eq_zero r hr,smul_zero]
  have hu₁ (r : ℤ) (hr : (-σ)*(r : ℝ) ≤ 0) :
      axialL2Projection r (formGraphGrad 0 0 u) = 0 := by
    rw [axialL2Projection_first_grad, hu.axialL2Projection_eq_zero r hr,smul_zero]
  have hp (T : CellL2 →L[ℂ] CellL2) (j : ℤ) (hj : -1 ≤ j ∧ j ≤ 1)
      (hT : ∀ r f, axialL2Projection r (T f) = T (axialL2Projection (r-j) f)) :
      inner ℂ (formGraphGrad 0 0 v) (T (formGraphValue 0 u)) = 0 ∧
      inner ℂ (formGraphValue 0 v) (T (formGraphGrad 0 0 u)) = 0 := by
    constructor <;> apply shiftPairing_zero_of_separated T j _ _ (fun r => hT r _)
    · intro r
      exact (hsign j r hj).imp (hv₁ r) (hu.axialL2Projection_eq_zero (r-j))
    · intro r
      exact (hsign j r hj).imp (hv.axialL2Projection_eq_zero r) (hu₁ (r-j))
  have hD := hp (envelopeRealMultiplier a ha) 0 (by omega) (fun r f => by
    simpa only [sub_zero] using (envelopeRealMultiplier_axial a ha r f).symm)
  have hL := hp (harmonicShift β hβ 1) 1 (by omega) (harmonicShift_axial_projection β hβ 1)
  have hR := hp (harmonicShift (fun y => conj (β y)) (Complex.continuous_conj.comp hβ) (-1)) (-1)
    (by omega) (harmonicShift_axial_projection (fun y => conj (β y)) (Complex.continuous_conj.comp hβ) (-1))
  simp only [axialProfileDerivative,add_apply,ContinuousLinearMap.comp_apply,inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]
  rw [firstHarmonicMultiplier_decomposition a ha β hβ (formGraphValue 0 u),
    firstHarmonicMultiplier_decomposition a ha β hβ (formGraphGrad 0 0 u)]
  simp only [inner_add_right,hD.1,hD.2,hL.1,hL.2,hR.1,hR.2,add_zero]

/-- Kernel-ready sign estimate for the derivative of the linked physical
stationary pencil. The margin is uniform in the phase and energy. -/
theorem stationaryFirstHarmonic_linkedSlope_signed (a : TransverseCell → ℝ) (ha : Continuous a)
    (β : TransverseCell → ℂ) (hβ : Continuous β) (h : ∀ y, 2*‖β y‖ < a y)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous fun y => G y i j)
    (b c : Fin 2 → ℝ) (E : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {u : formGraph 0} (hu : SignedAxialSupport σ u) (hu₀ : u ≠ 0) :
    let α := firstHarmonicProfile a β
    let hA := continuous_boundedField (stationaryField_continuous α G c
      (firstHarmonicProfile_continuous ha hβ) hG)
    0 < σ*(inner ℂ u ((deriv (fun s : ℝ =>
      formPencil (stationaryField α G c) hA E (linkedPhase b c s)) 0) u)).re := by
  dsimp only
  rw [stationaryField_deriv_formPencil_linked (firstHarmonicProfile a β) G b c
    (firstHarmonicProfile_continuous ha hβ) hG]
  exact firstHarmonicDerivative_strict_signed a ha β hβ h hσ hu hu₀

/-- There is no positive-to-negative block in the derivative of the
physical linked pencil. -/
theorem stationaryFirstHarmonic_linkedSlope_opposite_zero
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous fun y => G y i j)
    (b c : Fin 2 → ℝ) (E : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {v u : formGraph 0} (hv : SignedAxialSupport σ v) (hu : SignedAxialSupport (-σ) u) :
    let α := firstHarmonicProfile a β
    let hA := continuous_boundedField (stationaryField_continuous α G c
      (firstHarmonicProfile_continuous ha hβ) hG)
    inner ℂ v ((deriv (fun s : ℝ =>
      formPencil (stationaryField α G c) hA E (linkedPhase b c s)) 0) u) = 0 := by
  dsimp only
  rw [stationaryField_deriv_formPencil_linked (firstHarmonicProfile a β) G b c
    (firstHarmonicProfile_continuous ha hβ) hG]
  exact firstHarmonicDerivative_opposite_pairing_zero a ha β hβ hσ hv hu

end PeriodicAcoustic.Class35
