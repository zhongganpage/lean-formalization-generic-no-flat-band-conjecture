import PeriodicAcoustic.Class38LayeredPhysicalCross
import PeriodicAcoustic.Class38LayeredPhysicalBridgeNorm
import PeriodicAcoustic.Class43FibreSpectralShell
import PeriodicAcoustic.InertiaBracket
import PeriodicAcoustic.Class37StrongTransverse

/-! Exact weak commutator for a smooth last-coordinate envelope. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace ContDiff

namespace PeriodicAcoustic.Class41

open Class37 Class38 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem smoothPeriodic_conj {h : Cell → ℂ} (hs : SmoothPeriodicScalar h) :
    SmoothPeriodicScalar (fun x => conj (h x)) :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.comp hs

private theorem smoothMul_ae (h : Cell → ℂ) (hs : SmoothPeriodicScalar h) (u : CellL2) :
    ∀ᵐ x : Cell ∂volume, smoothL2Mul h hs u x = h x*u x :=
  continuousScalarL2Mul_ae ⟨h,hs.continuous⟩ u

private theorem smoothMul_momentum_zero (h : Cell → ℂ) (hs : SmoothPeriodicScalar h)
    (j : Fin 3) (hj : ∀ x t, h (x+coordinateShift j t) = h x) (u : CellL2) :
    smoothL2Mul (scalarMomentum j h) (smooth_scalarMomentum hs j) u = 0 := by
  apply Lp.ext
  filter_upwards [smoothMul_ae _ (smooth_scalarMomentum hs j) u, Lp.coeFn_zero ℂ 2
    (volume : Measure Cell)] with x hx hz
  rw [hx,hz]
  simp only [scalarMomentum, coordinateDeriv, hj, deriv_const, mul_zero, zero_mul, Pi.zero_apply]

private theorem fieldEntry_zero_of_zero
    (A : Field) (hA : BoundedField A) (i j : Fin 3)
    (h : ∀ x, A x i j = 0) (u : CellL2) :
    fieldEntryCLM A hA i j u = 0 := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae A hA i j u, Lp.coeFn_zero ℂ 2 (volume : Measure Cell)]
    with x hx hz
  rw [hx,hz,h x,Complex.ofReal_zero,zero_mul]
  rfl

private theorem diagonal_weakForm
    (A : Field) (hA : BoundedField A) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    {k : Phase} (v u : formGraph k) :
    weakForm A (formGraphEquiv k v) (formGraphEquiv k u) =
      ∑ i : Fin 3, inner ℂ (formGraphGrad k i v) (fieldEntryCLM A hA i i (formGraphGrad k i u)) := by
  rw [weakForm_eq_fieldEntryCLM A hA]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
  intro j _ hj
  change inner ℂ (formGraphGrad k i v) (fieldEntryCLM A hA i j (formGraphGrad k j u)) = 0
  rw [fieldEntry_zero_of_zero A hA i j (fun x => hdiag x i j hj.symm),inner_zero_right]

private theorem smoothMul_shift_fieldEntry_inner_move
    (A : Field) (hA : BoundedField A) (i j : Fin 3)
    (h : Cell → ℂ) (hs : SmoothPeriodicScalar h) (r : Index) (v u : CellL2) :
    inner ℂ v (fieldEntryCLM A hA i j (smoothL2Mul h hs (characterL2Mul r u))) =
      inner ℂ (smoothL2Mul (fun x => conj (h x)) (smoothPeriodic_conj hs)
        (characterL2Mul (-r) v)) (fieldEntryCLM A hA i j u) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fieldEntryCLM_ae A hA i j (smoothL2Mul h hs (characterL2Mul r u)),
    smoothMul_ae h hs (characterL2Mul r u), characterL2Mul_ae r u,
    smoothMul_ae (fun x => conj (h x)) (smoothPeriodic_conj hs) (characterL2Mul (-r) v),
    characterL2Mul_ae (-r) v,fieldEntryCLM_ae A hA i j u] with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₁,h₂,h₃,h₄,h₅,h₆,RCLike.inner_apply,mFourier_neg,map_mul,Complex.conj_conj]
  ring

private theorem smoothMul_shift_inner_move
    (h : Cell → ℂ) (hs : SmoothPeriodicScalar h) (r : Index) (v u : CellL2) :
    inner ℂ v (smoothL2Mul h hs (characterL2Mul r u)) =
      inner ℂ (smoothL2Mul (fun x => conj (h x)) (smoothPeriodic_conj hs) (characterL2Mul (-r) v)) u := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [smoothMul_ae h hs (characterL2Mul r u), characterL2Mul_ae r u,
    smoothMul_ae (fun x => conj (h x)) (smoothPeriodic_conj hs) (characterL2Mul (-r) v),
    characterL2Mul_ae (-r) v] with x h₁ h₂ h₃ h₄
  simp only [h₁,h₂,h₃,h₄,RCLike.inner_apply,mFourier_neg,map_mul,Complex.conj_conj]
  ring

private theorem smoothMul_ratio_fieldEntry
    (A : Field) (hA : BoundedField A) (h e : Cell → ℂ)
    (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (A x 1 1 : ℂ)*h x = e x) (u : CellL2) :
    fieldEntryCLM A hA 1 1 (smoothL2Mul h hs u) = smoothL2Mul e he u := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae A hA 1 1 (smoothL2Mul h hs u),
    smoothMul_ae h hs u,smoothMul_ae e he u] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃,← mul_assoc,hfrac]

set_option maxHeartbeats 1500000 in
private theorem layeredWeak_cross
    (A : Field) (hA : BoundedField A) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    (h : Cell → ℂ) (hs : SmoothPeriodicScalar h)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    {k l : Phase} (hli : ∀ i : Fin 3, i ≠ 1 → l i = k i) (m q : ℤ)
    (u : formGraph k) (v : formGraph l)
    (hu : physicalFirstChannel m (formGraphValue k u))
    (hv : physicalFirstChannel (m+q) (formGraphValue l v))
    (U : formGraph l →L[ℂ] formGraph l) (V : formGraph k →L[ℂ] formGraph k)
    (hU : GraphMultiplier l (smoothL2Mul h hs)
      (fun i => smoothL2Mul (scalarMomentum i h) (smooth_scalarMomentum hs i)) U)
    (hV : GraphMultiplier k (smoothL2Mul (fun x => conj (h x)) (smoothPeriodic_conj hs))
      (fun i => smoothL2Mul (scalarMomentum i (fun x => conj (h x)))
        (smooth_scalarMomentum (smoothPeriodic_conj hs) i)) V) :
    let W := transferFirstChannel k l q u
    let Z := transferFirstChannel l k (-q) v
    let p := 2*Real.pi*(m:ℝ)+k 1
    let p' := 2*Real.pi*((m+q:ℤ):ℝ)+l 1
    let B := fieldEntryCLM A hA 1 1
    let F := fieldEntryCLM A hA 2 2
    let H := smoothL2Mul h hs
    let D := smoothL2Mul (scalarMomentum 2 h) (smooth_scalarMomentum hs 2)
    let D' := smoothL2Mul (scalarMomentum 2 (fun x => conj (h x)))
      (smooth_scalarMomentum (smoothPeriodic_conj hs) 2)
    weakForm A (formGraphEquiv l v) (formGraphEquiv l (U W)) -
      weakForm A (formGraphEquiv k (V Z)) (formGraphEquiv k u) =
      ((p'^2-p^2 : ℝ) : ℂ)*inner ℂ (formGraphValue l v) (B (H (formGraphValue l W))) +
      (inner ℂ (formGraphGrad l 2 v) (F (D (formGraphValue l W))) -
       inner ℂ (D' (formGraphValue k Z)) (F (formGraphGrad k 2 u))) := by
  dsimp only
  let W := transferFirstChannel k l q u
  let Z := transferFirstChannel l k (-q) v
  let p := 2*Real.pi*(m:ℝ)+k 1
  let p' := 2*Real.pi*((m+q:ℤ):ℝ)+l 1
  let B := fieldEntryCLM A hA 1 1
  let H := smoothL2Mul h hs
  let H' := smoothL2Mul (fun x => conj (h x)) (smoothPeriodic_conj hs)
  let D (i : Fin 3) := smoothL2Mul (scalarMomentum i h) (smooth_scalarMomentum hs i)
  let D' (i : Fin 3) := smoothL2Mul (scalarMomentum i (fun x => conj (h x)))
    (smooth_scalarMomentum (smoothPeriodic_conj hs) i)
  have hgradU (i : Fin 3) : formGraphGrad l i (U W) = H (formGraphGrad l i W)+D i (formGraphValue l W) :=
    hU.grad _ _
  have hgradV (i : Fin 3) : formGraphGrad k i (V Z) = H' (formGraphGrad k i Z)+D' i (formGraphValue k Z) :=
    hV.grad _ _
  have hD (i : Fin 3) (hi : i ≠ 2) (y : CellL2) : D i y = 0 :=
    smoothMul_momentum_zero h hs i (hstationary i hi) y
  have hD' (i : Fin 3) (hi : i ≠ 2) (y : CellL2) : D' i y = 0 :=
    smoothMul_momentum_zero _ (smoothPeriodic_conj hs) i
      (fun x t => congrArg (fun z : ℂ => conj z) (hstationary i hi x t)) y
  have hoff (i : Fin 3) (hi : i ≠ 1) :
      inner ℂ (formGraphGrad l i v) (fieldEntryCLM A hA i i (H (formGraphGrad l i W))) =
        inner ℂ (H' (formGraphGrad k i Z)) (fieldEntryCLM A hA i i (formGraphGrad k i u)) := by
    rw [show formGraphGrad l i W = _ from transferFirstChannel_grad_offFirst q u hi (hli i hi),
      show formGraphGrad k i Z = _ from transferFirstChannel_grad_offFirst (-q) v hi (hli i hi).symm,
      firstChannelCharacter_neg]
    exact smoothMul_shift_fieldEntry_inner_move A hA i i h hs _ _ _
  have hW : formGraphGrad l 1 W = (p' : ℂ) • formGraphValue l W :=
    physicalFirstChannel_grad (transferFirstChannel_support (l := l) (q := q) hu)
  have hZ : formGraphGrad k 1 Z = (p : ℂ) • formGraphValue k Z :=
    physicalFirstChannel_grad (show physicalFirstChannel m (formGraphValue k Z) from by
      simpa only [Z,add_neg_cancel_right] using (transferFirstChannel_support (l := k) (q := -q) hv))
  have hfirst : inner ℂ (formGraphValue l v) (B (H (formGraphValue l W))) =
      inner ℂ (H' (formGraphValue k Z)) (B (formGraphValue k u)) := by
    rw [show formGraphValue l W = _ from transferFirstChannel_value _ _ _ _,
      show formGraphValue k Z = _ from transferFirstChannel_value _ _ _ _,firstChannelCharacter_neg]
    exact smoothMul_shift_fieldEntry_inner_move A hA 1 1 h hs _ _ _
  change weakForm A (formGraphEquiv l v) (formGraphEquiv l (U W)) -
    weakForm A (formGraphEquiv k (V Z)) (formGraphEquiv k u) = _
  rw [diagonal_weakForm A hA hdiag,diagonal_weakForm A hA hdiag,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [hgradU,hgradV,map_add,inner_add_right,inner_add_left]
  rw [hoff 0 (by decide),hoff 2 (by decide),
    hD 0 (by decide),hD 1 (by decide),hD' 0 (by decide),hD' 1 (by decide),
    hW,hZ,physicalFirstChannel_grad hu,physicalFirstChannel_grad hv]
  change _ = ((p'^2-p^2 : ℝ) : ℂ)*inner ℂ (formGraphValue l v) (B (H (formGraphValue l W))) +
    (inner ℂ (formGraphGrad l 2 v) (fieldEntryCLM A hA 2 2 (D 2 (formGraphValue l W))) -
     inner ℂ (D' 2 (formGraphValue k Z)) (fieldEntryCLM A hA 2 2 (formGraphGrad k 2 u)))
  simp only [map_zero,inner_zero_right,inner_zero_left,add_zero,map_smul,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  rw [← hfirst]
  simp only [p,p',B]
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- Weak residual identity for an arbitrary smooth complex envelope with
`B h = e`.  Both residuals are centered at the same real energy. -/
theorem layeredEnvelope_residual_cross
    (A : Field) (hA : BoundedField A) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    (h e : Cell → ℂ) (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (A x 1 1 : ℂ)*h x = e x)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    {k l : Phase} (hli : ∀ i : Fin 3, i ≠ 1 → l i = k i) (m q : ℤ) (E : ℝ)
    (u : formGraph k) (v : formGraph l)
    (hu : physicalFirstChannel m (formGraphValue k u))
    (hv : physicalFirstChannel (m+q) (formGraphValue l v))
    (f g : CellL2)
    (hf : ∀ w : formGraph k, weakForm A (formGraphEquiv k w) (formGraphEquiv k u) =
      inner ℂ (formGraphValue k w) (f+(E : ℂ) • formGraphValue k u))
    (hg : ∀ w : formGraph l, weakForm A (formGraphEquiv l w) (formGraphEquiv l v) =
      inner ℂ (formGraphValue l w) (g+(E : ℂ) • formGraphValue l v)) :
    let Δ := (2*Real.pi*((m+q:ℤ):ℝ)+l 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2
    let C := characterL2Mul (firstChannelCharacter q)
    let C' := characterL2Mul (firstChannelCharacter (-q))
    let F := fieldEntryCLM A hA 2 2
    let H := smoothL2Mul h hs
    let D := smoothL2Mul (scalarMomentum 2 h) (smooth_scalarMomentum hs 2)
    let D' := smoothL2Mul (scalarMomentum 2 (fun x => conj (h x)))
      (smooth_scalarMomentum (smoothPeriodic_conj hs) 2)
    ((Δ : ℝ) : ℂ)*inner ℂ (formGraphValue l v) (smoothL2Mul e he (C (formGraphValue k u))) =
      (inner ℂ g (H (C (formGraphValue k u))) - inner ℂ (formGraphValue l v) (H (C f))) -
      (inner ℂ (formGraphGrad l 2 v) (F (D (C (formGraphValue k u)))) -
        inner ℂ (D' (C' (formGraphValue l v))) (F (formGraphGrad k 2 u))) := by
  dsimp only
  obtain ⟨U,hU⟩ := exists_smoothGraphMultiplier l h hs
  obtain ⟨V,hV⟩ := exists_smoothGraphMultiplier k (fun x => conj (h x)) (smoothPeriodic_conj hs)
  have hA_sym (x : Cell) (i j : Fin 3) : A x i j = A x j i := by
    by_cases hij : i = j
    · subst j; rfl
    · rw [hdiag x i j hij,hdiag x j i (Ne.symm hij)]
  have hCross := layeredWeak_cross A hA hdiag h hs hstationary hli m q u v hu hv U V hU hV
  dsimp only at hCross
  rw [← Inertia.weakForm_conjugate hA_sym, hg, hf, inner_conj_symm, hU.value, hV.value] at hCross
  simp only [transferFirstChannel_value,smoothMul_ratio_fieldEntry A hA h e hs he hfrac,
    firstChannelCharacter_neg, inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal] at hCross
  rw [← smoothMul_shift_inner_move h hs,← smoothMul_shift_inner_move h hs] at hCross
  simp only [firstChannelCharacter_neg]
  linear_combination -hCross

private theorem scalarMomentum_conj_norm (h : Cell → ℂ) (hs : SmoothPeriodicScalar h)
    (j : Fin 3) (x : Cell) :
    ‖scalarMomentum j (fun y => conj (h y)) x‖ = ‖scalarMomentum j h x‖ := by
  let C := Complex.conjCLE.toContinuousLinearMap
  have hc := C.hasFDerivAt.comp_hasDerivAt 0 (hs.hasDerivAt_translate x j 0)
  have he := hc.deriv
  change coordinateDeriv j (fun y => conj (h y)) x =
    conj (coordinateDeriv j h (x + coordinateShift j 0)) at he
  rw [coordinateShift_zero,add_zero] at he
  simp only [scalarMomentum,he,norm_mul,Complex.norm_conj]

private theorem mul_apply_le {P : CellL2 →L[ℂ] CellL2} {M : ℝ} (h : ‖P‖ ≤ M) (u : CellL2) :
    ‖P u‖ ≤ M*‖u‖ :=
  (P.le_opNorm u).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

set_option maxHeartbeats 1000000 in
/-- The numerator has the two residual contributions and only first
last-coordinate derivatives. Positivity of the shell controls these
derivatives by the square root of the upper shell energy divided by the floor. -/
theorem layeredEnvelope_residual_pairing_norm_le
    (A : Field) (hA : BoundedField A) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    (h e : Cell → ℂ) (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (A x 1 1 : ℂ)*h x = e x)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    {k l : Phase} (hli : ∀ i : Fin 3, i ≠ 1 → l i = k i) (m q : ℤ) (E : ℝ)
    (u : formGraph k) (v : formGraph l)
    (hu : physicalFirstChannel m (formGraphValue k u))
    (hv : physicalFirstChannel (m+q) (formGraphValue l v))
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
    let Δ := (2*Real.pi*((m+q:ℤ):ℝ)+l 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2
    let C := characterL2Mul (firstChannelCharacter q)
    |Δ| * ‖inner ℂ (formGraphValue l v) (smoothL2Mul e he (C (formGraphValue k u)))‖ ≤
      (2*L*Hmax+2*K*Fmax*Dmax)*‖formGraphValue l v‖*‖formGraphValue k u‖ := by
  dsimp only
  let M := smoothL2Mul h hs
  let D := smoothL2Mul (scalarMomentum 2 h) (smooth_scalarMomentum hs 2)
  let D' := smoothL2Mul (scalarMomentum 2 (fun x => conj (h x)))
    (smooth_scalarMomentum (smoothPeriodic_conj hs) 2)
  let F := fieldEntryCLM A hA 2 2
  let U := formGraphValue k u
  let V := formGraphValue l v
  let C := characterL2Mul (firstChannelCharacter q)
  let C' := characterL2Mul (firstChannelCharacter (-q))
  have hH0 : 0 ≤ Hmax := (norm_nonneg _).trans (hH 0)
  have hD0 : 0 ≤ Dmax := (norm_nonneg _).trans (hD 0)
  have hF0 : 0 ≤ Fmax := (norm_nonneg _).trans hF
  have hMn : ‖M‖ ≤ Hmax := smoothL2Mul_opNorm_le_of_pointwise h hs hH0 hH
  have hDn : ‖D‖ ≤ Dmax := smoothL2Mul_opNorm_le_of_pointwise _ _ hD0 hD
  have hD'n : ‖D'‖ ≤ Dmax :=
    smoothL2Mul_opNorm_le_of_pointwise _ _ hD0 (fun x => by rw [scalarMomentum_conj_norm h hs]; exact hD x)
  have mU : ‖M (C U)‖ ≤ Hmax*‖U‖ := by
    simpa only [C,characterL2Mul_norm_eq] using mul_apply_le hMn (C U)
  have mf : ‖M (C f)‖ ≤ Hmax*(L*‖U‖) := by
    have hm : ‖M (C f)‖ ≤ Hmax*‖f‖ := by
      simpa only [C,characterL2Mul_norm_eq] using mul_apply_le hMn (C f)
    exact hm.trans (mul_le_mul_of_nonneg_left hfL hH0)
  have du : ‖F (D (C U))‖ ≤ Fmax*(Dmax*‖U‖) := by
    have hd : ‖D (C U)‖ ≤ Dmax*‖U‖ := by
      simpa only [C,characterL2Mul_norm_eq] using mul_apply_le hDn (C U)
    exact (mul_apply_le hF _).trans (mul_le_mul_of_nonneg_left hd hF0)
  have dv : ‖D' (C' V)‖ ≤ Dmax*‖V‖ := by
    simpa only [C',characterL2Mul_norm_eq] using mul_apply_le hD'n (C' V)
  have fu : ‖F (formGraphGrad k 2 u)‖ ≤ Fmax*(K*‖U‖) :=
    (mul_apply_le hF _).trans (mul_le_mul_of_nonneg_left huK hF0)
  have h := congrArg norm (layeredEnvelope_residual_cross A hA hdiag h e hs he hfrac
    hstationary hli m q E u v hu hv f g hf hg)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
  rw [h]
  change ‖(inner ℂ g (M (C U)) - inner ℂ V (M (C f))) -
      (inner ℂ (formGraphGrad l 2 v) (F (D (C U))) -
       inner ℂ (D' (C' V)) (F (formGraphGrad k 2 u)))‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))
     ((norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)))).trans ?_
  calc
    _ ≤ (L*‖V‖)*(Hmax*‖U‖) + ‖V‖*(Hmax*(L*‖U‖)) +
        ((K*‖V‖)*(Fmax*(Dmax*‖U‖)) + (Dmax*‖V‖)*(Fmax*(K*‖U‖))) :=
      add_le_add
        (add_le_add (mul_le_mul hgL mU (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left mf (norm_nonneg _)))
        (add_le_add (mul_le_mul hvK du (norm_nonneg _) (by positivity))
          (mul_le_mul dv fu (norm_nonneg _) (by positivity)))
    _ = _ := by ring

private theorem centeredWeakLift_lastGrad_le
    (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {k : Phase} {E L : ℝ} (hEL : 0 ≤ E+L) (u : formGraph k) (f : CellL2)
    (hweak : ∀ w : formGraph k, weakForm A (formGraphEquiv k w) (formGraphEquiv k u) =
      inner ℂ (formGraphValue k w) (f+(E : ℂ) • formGraphValue k u))
    (hf : ‖f‖ ≤ L*‖formGraphValue k u‖) :
    ‖formGraphGrad k 2 u‖ ≤ Real.sqrt ((E+L)/a)*‖formGraphValue k u‖ := by
  let U := formGraphEquiv k u
  have hFlo := weakForm_floor hA hell U
  rw [kinetic,(gradient_parseval k U.val U.grad U.grad_coeff).tsum_eq,hweak u] at hFlo
  simp_rw [← mass_fourierCoeff,mass_eq_norm] at hFlo
  have hSum : ‖U.grad 2‖^2 ≤ ∑ j, ‖U.grad j‖^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖U.grad j‖) (Finset.mem_univ (2 : Fin 3))
  have hLow := (mul_le_mul_of_nonneg_left hSum ha.le).trans hFlo
  have hHigh : (inner ℂ U.val (f+(E:ℂ) • U.val)).re ≤ (E+L)*‖U.val‖^2 := by
    have hNorm : (inner ℂ U.val U.val).re = ‖U.val‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul,hNorm]
    have hPair := (Complex.re_le_norm (inner ℂ U.val f)).trans (norm_inner_le_norm U.val f)
    have hBound := mul_le_mul_of_nonneg_left hf (norm_nonneg U.val)
    change ‖U.val‖ * ‖f‖ ≤ ‖U.val‖*(L*‖U.val‖) at hBound
    calc
      _ ≤ ‖U.val‖*(L*‖U.val‖)+E*‖U.val‖^2 := add_le_add (hPair.trans hBound) le_rfl
      _ = _ := by ring
  change ‖U.grad 2‖ ≤ Real.sqrt ((E+L)/a)*‖U.val‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (div_nonneg hEL ha.le)]
  have hDiv : ‖U.grad 2‖^2 ≤ ((E+L)*‖U.val‖^2)/a :=
    (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hLow.trans hHigh)
  calc
    _ ≤ ((E+L)*‖U.val‖^2)/a := hDiv
    _ = _ := by ring

private theorem physicalShell_centeredWeakLift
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

/-- The physical spectral shell sandwich bound for any smooth envelope
with last-coordinate quotient `h = e / B`. -/
theorem layeredEnvelope_shell_pairing_norm_le
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hAs : ∀ x i j, A x i j = A x j i) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    (h e : Cell → ℂ) (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (A x 1 1 : ℂ)*h x = e x)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    {k l : Phase} (hli : ∀ i : Fin 3, i ≠ 1 → l i = k i) (m q : ℤ)
    (E : ℝ) {L : ℝ} (hL : 0 ≤ L) (hEL : 0 ≤ E+L)
    {u v : CellL2}
    (hu : u ∈ realFibreSpectralShell A hA a ha hell hAs k (E-L) (E+L))
    (hv : v ∈ realFibreSpectralShell A hA a ha hell hAs l (E-L) (E+L))
    (huc : physicalFirstChannel m u) (hvc : physicalFirstChannel (m+q) v)
    {Hmax Dmax Fmax : ℝ} (hH : ∀ x, ‖h x‖ ≤ Hmax) (hD : ∀ x, ‖scalarMomentum 2 h x‖ ≤ Dmax)
    (hF : ‖fieldEntryCLM A hA 2 2‖ ≤ Fmax) :
    let Δ := (2*Real.pi*((m+q:ℤ):ℝ)+l 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2
    let C := characterL2Mul (firstChannelCharacter q)
    |Δ| * ‖inner ℂ v (smoothL2Mul e he (C u))‖ ≤
      (2*L*Hmax+2*Real.sqrt ((E+L)/a)*Fmax*Dmax)*‖v‖*‖u‖ := by
  dsimp only
  obtain ⟨U,f,hU,hf,hwu⟩ := physicalShell_centeredWeakLift A hA a ha hell hAs k E L hL hu
  obtain ⟨V,g,hV,hg,hwv⟩ := physicalShell_centeredWeakLift A hA a ha hell hAs l E L hL hv
  have hf' := hU.symm ▸ hf
  have hg' := hV.symm ▸ hg
  have hgU := centeredWeakLift_lastGrad_le A hA ha hell hEL U f hwu hf'
  have hgV := centeredWeakLift_lastGrad_le A hA ha hell hEL V g hwv hg'
  have hBound := layeredEnvelope_residual_pairing_norm_le A hA hdiag h e hs he hfrac
    hstationary hli m q E U V (hU.symm ▸ huc) (hV.symm ▸ hvc) f g hwu hwv
    hL (Real.sqrt_nonneg _) hH hD hF hf' hg' hgU hgV
  rwa [hU,hV] at hBound

private theorem lastCoordinate_smoothMul_channel_commute
    (e : Cell → ℂ) (he : SmoothPeriodicScalar e)
    (hinv : ∀ x y : Cell, x 2 = y 2 → e x = e y)
    (m : ℤ) (u : CellL2) :
    firstChannelL2Projection m (smoothL2Mul e he u) =
      smoothL2Mul e he (firstChannelL2Projection m u) := by
  let er (x : Cell) := (e x).re
  let ei (x : Cell) := (e x).im
  let hr := continuous_boundedPotential (Complex.continuous_re.comp he.continuous)
  let hi := continuous_boundedPotential (Complex.continuous_im.comp he.continuous)
  let R := potentialOperator er hr
  let I := potentialOperator ei hi
  have hInv : ∀ (j : Fin 3), j ∈ ({1} : Finset (Fin 3)) → ∀ t : UnitAddCircle,
      ∀ x : Cell, e (x+Pi.single j t) = e x := by
    intro j hj t x
    have hj1 : j = 1 := Finset.mem_singleton.mp hj
    subst j
    apply hinv
    simp
  have hR : PassiveInvariantScalar {1} er := fun j hj t =>
    Filter.Eventually.of_forall (fun x => congrArg Complex.re (hInv j hj t x))
  have hI : PassiveInvariantScalar {1} ei := fun j hj t =>
    Filter.Eventually.of_forall (fun x => congrArg Complex.im (hInv j hj t x))
  have hdecomp (w : CellL2) : smoothL2Mul e he w = R w+Complex.I • I w := by
    apply Lp.ext
    filter_upwards [smoothMul_ae e he w, potentialOperator_ae er hr w, potentialOperator_ae ei hi w,
      Lp.coeFn_add (R w) (Complex.I • I w), Lp.coeFn_smul Complex.I (I w)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄]
    change e x*w x = R w x+(Complex.I • I w : CellL2) x
    rw [h₅,Pi.smul_apply,h₂,h₃]
    change e x*w x = (↑(e x).re : ℂ)*w x+Complex.I*((↑(e x).im : ℂ)*w x)
    nth_rw 1 [← Complex.re_add_im (e x)]
    ring
  rw [hdecomp,hdecomp,map_add,map_smul,
    firstChannelL2Projection_potential_commute er hr hR,firstChannelL2Projection_potential_commute ei hi hI]

set_option maxHeartbeats 1500000 in
/-- A full physical shift has a uniform norm bound if each source channel
either has the stated squared-momentum separation or has an empty shell. -/
theorem layeredEnvelope_shell_shift_opNorm_le
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hAs : ∀ x i j, A x i j = A x j i) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    (hinv : ∀ i j, PassiveInvariantScalar {1} (fun x => A x i j))
    (h e : Cell → ℂ) (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (A x 1 1 : ℂ)*h x = e x)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    (hinve : ∀ x y : Cell, x 2 = y 2 → e x = e y)
    {k l : Phase} (hli : ∀ i : Fin 3, i ≠ 1 → l i = k i) (q : ℤ)
    (E : ℝ) {L δ : ℝ} (hL : 0 ≤ L) (hEL : 0 ≤ E+L) (hδ : 0 < δ)
    {Hmax Dmax Fmax : ℝ} (hH : ∀ x, ‖h x‖ ≤ Hmax) (hD : ∀ x, ‖scalarMomentum 2 h x‖ ≤ Dmax)
    (hF : ‖fieldEntryCLM A hA 2 2‖ ≤ Fmax)
    (hgood : ∀ m : ℤ,
      δ ≤ |(2*Real.pi*((m+q:ℤ):ℝ)+l 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2| ∨
      ∀ u : CellL2, u ∈ realFibreSpectralShell A hA a ha hell hAs k (E-L) (E+L) →
        physicalFirstChannel m u → u = 0) :
    let P := realFibreSpectralShellProjection A hA a ha hell hAs l (E-L) (E+L)
    let Q := realFibreSpectralShellProjection A hA a ha hell hAs k (E-L) (E+L)
    ‖P.comp ((smoothL2Mul e he).comp ((characterL2Mul (firstChannelCharacter q)).comp Q))‖ ≤
      (2*L*Hmax+2*Real.sqrt ((E+L)/a)*Fmax*Dmax)/δ := by
  let W := realFibreSpectralShell A hA a ha hell hAs l (E-L) (E+L)
  let Z := realFibreSpectralShell A hA a ha hell hAs k (E-L) (E+L)
  let P := realFibreSpectralShellProjection A hA a ha hell hAs l (E-L) (E+L)
  let Q := realFibreSpectralShellProjection A hA a ha hell hAs k (E-L) (E+L)
  let B := smoothL2Mul e he
  let C := characterL2Mul (firstChannelCharacter q)
  let M := 2*L*Hmax+2*Real.sqrt ((E+L)/a)*Fmax*Dmax
  have hH0 : 0 ≤ Hmax := (norm_nonneg _).trans (hH 0)
  have hD0 : 0 ≤ Dmax := (norm_nonneg _).trans (hD 0)
  have hF0 : 0 ≤ Fmax := (norm_nonneg _).trans hF
  have hP (m : ℤ) (u : CellL2) : firstChannelL2Projection m (P u) = P (firstChannelL2Projection m u) :=
    (firstChannelL2Projection_realFibreSpectralShell_commute A hA hinv a ha hell hAs l (E-L) (E+L) m u).symm
  have hQ (m : ℤ) (u : CellL2) : firstChannelL2Projection m (Q u) = Q (firstChannelL2Projection m u) :=
    (firstChannelL2Projection_realFibreSpectralShell_commute A hA hinv a ha hell hAs k (E-L) (E+L) m u).symm
  have hPn : ‖P‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact W.norm_starProjection_apply_le u
  have hQn : ‖Q‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact Z.norm_starProjection_apply_le u
  change ‖P.comp (B.comp (C.comp Q))‖ ≤ M/δ
  apply opNorm_layeredFirstChannel_sandwich_le P Q B q (by dsimp only [M]; positivity) hP hQ
    (lastCoordinate_smoothMul_channel_commute e he hinve)
    (fun u v => W.starProjection_isSymmetric u v) hPn hQn
  intro m u v
  let U := Q (firstChannelL2Projection m u)
  let V := P (firstChannelL2Projection (m+q) v)
  have hUs : U ∈ Z := Z.starProjection_apply_mem _
  have hVs : V ∈ W := W.starProjection_apply_mem _
  have hUc : physicalFirstChannel m U := (firstChannelL2Projection_eq_self_iff _ _).mp (by
    dsimp only [U]
    rw [hQ,firstChannelL2Projection_idempotent])
  have hVc : physicalFirstChannel (m+q) V := (firstChannelL2Projection_eq_self_iff _ _).mp (by
    dsimp only [V]
    rw [hP,firstChannelL2Projection_idempotent])
  change ‖inner ℂ V (B (C U))‖ ≤ (M/δ)*‖V‖*‖U‖
  rcases hgood m with hsep | hempty
  · have hn := layeredEnvelope_shell_pairing_norm_le A hA a ha hell hAs hdiag h e hs he hfrac
      hstationary hli m q E hL hEL hUs hVs hUc hVc hH hD hF
    dsimp only at hn
    calc
      _ ≤ (M*‖V‖*‖U‖)/δ := (le_div_iff₀ hδ).mpr (by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hsep (norm_nonneg _)).trans hn)
      _ = _ := by ring
  · simp only [hempty U hUs hUc,map_zero,inner_zero_right,norm_zero,mul_zero,le_refl]

end PeriodicAcoustic.Class41
