import PeriodicAcoustic.Class45CompensatedEnvelope
import PeriodicAcoustic.Class38LayeredPhysicalCross
import PeriodicAcoustic.InertiaBracket

/-! The compensated hop is compared directly in the physical forms.
Only the residual phase appears in the two last-coordinate terms. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace ContDiff

namespace PeriodicAcoustic.Class45

open Class38

attribute [local instance] circleHaarMeasureSpace

private theorem smoothConj {h : Cell → ℂ} (hs : SmoothPeriodicScalar h) :
    SmoothPeriodicScalar (fun x => conj (h x)) :=
  Complex.conjCLE.toContinuousLinearMap.contDiff.comp hs

private theorem smoothMul_ae (h : Cell → ℂ) (hs : SmoothPeriodicScalar h) (u : CellL2) :
    ∀ᵐ x : Cell ∂volume, smoothL2Mul h hs u x = h x*u x :=
  continuousScalarL2Mul_ae ⟨h,hs.continuous⟩ u

private theorem smoothMomentumMul_eq_zero (h : Cell → ℂ) (hs : SmoothPeriodicScalar h)
    (i : Fin 3) (hinv : ∀ x t, h (x+coordinateShift i t) = h x) (u : CellL2) :
    smoothL2Mul (scalarMomentum i h) (smooth_scalarMomentum hs i) u = 0 := by
  apply Lp.ext
  filter_upwards [smoothMul_ae _ (smooth_scalarMomentum hs i) u,
    Lp.coeFn_zero ℂ 2 (volume : Measure Cell)] with x hx hz
  rw [hx,hz]
  simp only [scalarMomentum,coordinateDeriv,hinv,deriv_const,mul_zero,zero_mul,Pi.zero_apply]

private theorem diagonalWeakForm
    (A : Field) (hA : BoundedField A) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    {k : Phase} (v u : formGraph k) :
    weakForm A (formGraphEquiv k v) (formGraphEquiv k u) =
      ∑ i : Fin 3, inner ℂ (formGraphGrad k i v) (fieldEntryCLM A hA i i (formGraphGrad k i u)) := by
  rw [weakForm_eq_fieldEntryCLM A hA]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
  intro j _ hj
  have hz : fieldEntryCLM A hA i j (formGraphGrad k j u) = 0 := by
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae A hA i j (formGraphGrad k j u),
      Lp.coeFn_zero ℂ 2 (volume : Measure Cell)] with x hx h0
    rw [hx,h0,hdiag x i j hj.symm,Complex.ofReal_zero,zero_mul]
    rfl
  change inner ℂ (formGraphGrad k i v) (fieldEntryCLM A hA i j (formGraphGrad k j u)) = 0
  rw [hz,inner_zero_right]

private theorem shiftInner_move
    (F : CellL2 →L[ℂ] CellL2) (a : Cell → ℂ)
    (hF : ∀ u : CellL2, ∀ᵐ x : Cell ∂volume, F u x = a x*u x)
    (h : Cell → ℂ) (hs : SmoothPeriodicScalar h) (n : Index) (v u : CellL2) :
    inner ℂ v (F (smoothL2Mul h hs (characterL2Mul n u))) =
      inner ℂ (smoothL2Mul (fun x => conj (h x)) (smoothConj hs)
        (characterL2Mul (-n) v)) (F u) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF (smoothL2Mul h hs (characterL2Mul n u)),
    smoothMul_ae h hs (characterL2Mul n u),characterL2Mul_ae n u,
    smoothMul_ae (fun x => conj (h x)) (smoothConj hs) (characterL2Mul (-n) v),
    characterL2Mul_ae (-n) v,hF u] with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₁,h₂,h₃,h₄,h₅,h₆,RCLike.inner_apply,mFourier_neg,map_mul,Complex.conj_conj]
  ring

private theorem shiftInner_move_fieldEntry
    (A : Field) (hA : BoundedField A) (i : Fin 3)
    (h : Cell → ℂ) (hs : SmoothPeriodicScalar h) (n : Index) (v u : CellL2) :
    inner ℂ v (fieldEntryCLM A hA i i (smoothL2Mul h hs (characterL2Mul n u))) =
      inner ℂ (smoothL2Mul (fun x => conj (h x)) (smoothConj hs)
        (characterL2Mul (-n) v)) (fieldEntryCLM A hA i i u) :=
  shiftInner_move (fieldEntryCLM A hA i i) (fun x => A x i i)
    (fieldEntryCLM_ae A hA i i) h hs n v u

private theorem shiftInner_move_plain
    (h : Cell → ℂ) (hs : SmoothPeriodicScalar h) (n : Index) (v u : CellL2) :
    inner ℂ v (smoothL2Mul h hs (characterL2Mul n u)) =
      inner ℂ (smoothL2Mul (fun x => conj (h x)) (smoothConj hs)
        (characterL2Mul (-n) v)) u := by
  simpa using shiftInner_move (ContinuousLinearMap.id ℂ CellL2) (fun _ => 1)
    (fun _ => Filter.Eventually.of_forall (by simp)) h hs n v u

private theorem smoothMul_fieldEntry_ratio
    (A : Field) (hA : BoundedField A) (h e : Cell → ℂ)
    (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (A x 1 1 : ℂ)*h x = e x) (u : CellL2) :
    fieldEntryCLM A hA 1 1 (smoothL2Mul h hs u) = smoothL2Mul e he u := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae A hA 1 1 (smoothL2Mul h hs u),
    smoothMul_ae h hs u,smoothMul_ae e he u] with x hx hh hy
  rw [hx,hh,hy,← mul_assoc,hfrac]

private theorem compensatedCharacter_neg (r s : ℤ) :
    (![0,-r,-s] : Index) = -(![0,r,s] : Index) := by
  funext i
  fin_cases i
  · change (0:ℤ) = -0
    simp
  · rfl
  · rfl

private theorem transfer_channel_support {k l : Phase} {m r s : ℤ} {u : formGraph k}
    (hu : physicalFirstChannel m (formGraphValue k u)) :
    physicalFirstChannel (m+r) (formGraphValue l (compensatedGraphTransfer k l r s u)) := by
  intro n hn
  rw [compensatedGraphTransfer_value,characterL2Mul_coeff]
  apply hu
  change n 1-r ≠ m
  omega

private theorem transfer_zero_grad {k l : Phase} (hphase : l 0 = k 0) (r s : ℤ)
    (u : formGraph k) :
    formGraphGrad l 0 (compensatedGraphTransfer k l r s u) =
      characterL2Mul ![0,r,s] (formGraphGrad k 0 u) := by
  rw [compensatedGraphTransfer,formGraphGrad_shift,characterGraphMul_grad,hphase,sub_self]
  simp

set_option maxHeartbeats 1500000 in
/-- Exact compensated pairing of two physical weak residuals at the
same energy. The tested vectors lie in the matching horizontal channels. -/
theorem compensatedEnvelope_residual_cross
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
      inner ℂ (formGraphValue l w) (g+(E : ℂ) • formGraphValue l v)) :
    let Δ := (2*Real.pi*((m+r:ℤ):ℝ)+l 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2
    let δ := l 2-k 2+2*Real.pi*s
    let C := characterL2Mul ![0,r,s]
    let C' := characterL2Mul ![0,-r,-s]
    let F := fieldEntryCLM A hA 2 2
    let H := smoothL2Mul h hs
    let R := compensatedEnvelopeRemainder h hs δ
    let R' := compensatedEnvelopeRemainder (fun x => conj (h x)) (smoothConj hs) (-δ)
    ((Δ : ℝ) : ℂ)*inner ℂ (formGraphValue l v) (smoothL2Mul e he (C (formGraphValue k u))) =
      (inner ℂ g (H (C (formGraphValue k u))) - inner ℂ (formGraphValue l v) (H (C f))) -
      (inner ℂ (formGraphGrad l 2 v) (F (R (C (formGraphValue k u)))) -
        inner ℂ (R' (C' (formGraphValue l v))) (F (formGraphGrad k 2 u))) := by
  dsimp only
  obtain ⟨U,hU⟩ := exists_smoothGraphMultiplier l h hs
  obtain ⟨V,hV⟩ := exists_smoothGraphMultiplier k (fun x => conj (h x)) (smoothConj hs)
  let n : Index := ![0,r,s]
  let C := characterL2Mul n
  let C' := characterL2Mul ![0,-r,-s]
  let δ := l 2-k 2+2*Real.pi*s
  let W := compensatedGraphTransfer k l r s u
  let Z := compensatedGraphTransfer l k (-r) (-s) v
  let P := 2*Real.pi*(m:ℝ)+k 1
  let Q := 2*Real.pi*((m+r:ℤ):ℝ)+l 1
  let H := smoothL2Mul h hs
  let H' := smoothL2Mul (fun x => conj (h x)) (smoothConj hs)
  let D := compensatedEnvelopeRemainder h hs δ
  let D' := compensatedEnvelopeRemainder (fun x => conj (h x)) (smoothConj hs) (-δ)
  let B := fieldEntryCLM A hA 1 1
  let F := fieldEntryCLM A hA 2 2
  let X := formGraphValue k u
  let Y := formGraphValue l v
  have hC' : C' = characterL2Mul (-n) := by
    dsimp only [C',n]
    rw [compensatedCharacter_neg]
  have hX : formGraphValue l W = C X := compensatedGraphTransfer_value k l r s u
  have hY : formGraphValue k Z = C' Y := compensatedGraphTransfer_value l k (-r) (-s) v
  have hδ' : k 2-l 2+2*Real.pi*((-s:ℤ):ℝ) = -δ := by
    simp only [δ,Int.cast_neg]
    ring
  have hOff (i : Fin 3) (hi : i ≠ 2) :
      formGraphGrad l i (U W) = H (formGraphGrad l i W) := by
    rw [hU.grad,smoothMomentumMul_eq_zero h hs i (hstationary i hi),add_zero]
  have hOff' (i : Fin 3) (hi : i ≠ 2) :
      formGraphGrad k i (V Z) = H' (formGraphGrad k i Z) := by
    rw [hV.grad,smoothMomentumMul_eq_zero _ (smoothConj hs) i
      (fun x t => congrArg (fun z : ℂ => conj z) (hstationary i hi x t)),add_zero]
  have hW1 : formGraphGrad l 1 W = (Q : ℂ) • C X := by
    rw [← hX]
    exact physicalFirstChannel_grad (transfer_channel_support (l := l) (r := r) (s := s) hu)
  have hZ1 : formGraphGrad k 1 Z = (P : ℂ) • C' Y := by
    rw [← hY]
    exact physicalFirstChannel_grad (show physicalFirstChannel m (formGraphValue k Z) by
      simpa only [Z,add_neg_cancel_right] using
        transfer_channel_support (l := k) (r := -r) (s := -s) hv)
  have hW2 : formGraphGrad l 2 (U W) =
      H (C (formGraphGrad k 2 u))+D (C X) := by
    dsimp only [D]
    rw [hU.grad,show formGraphGrad l 2 W = _ from compensatedGraphTransfer_last_grad k l r s u,
      hX,map_add,map_smul,compensatedEnvelopeRemainder,add_apply,smul_apply]
    abel
  have hZ2 : formGraphGrad k 2 (V Z) =
      H' (C' (formGraphGrad l 2 v))+D' (C' Y) := by
    dsimp only [D']
    rw [hV.grad,show formGraphGrad k 2 Z = _ from compensatedGraphTransfer_last_grad l k (-r) (-s) v,
      hδ',hY,map_add,map_smul,compensatedEnvelopeRemainder,add_apply,smul_apply]
    abel
  have hPair (i : Fin 3) (x y : CellL2) :
      inner ℂ y (fieldEntryCLM A hA i i (H (C x))) =
        inner ℂ (H' (C' y)) (fieldEntryCLM A hA i i x) := by
    rw [hC']
    exact shiftInner_move_fieldEntry A hA i h hs n y x
  have hPair' (x y : CellL2) : inner ℂ y (H (C x)) = inner ℂ (H' (C' y)) x := by
    rw [hC']
    exact shiftInner_move_plain h hs n y x
  have hCross :
      weakForm A (formGraphEquiv l v) (formGraphEquiv l (U W)) -
        weakForm A (formGraphEquiv k (V Z)) (formGraphEquiv k u) =
      ((Q^2-P^2 : ℝ) : ℂ)*inner ℂ Y (B (H (C X))) +
        (inner ℂ (formGraphGrad l 2 v) (F (D (C X))) -
          inner ℂ (D' (C' Y)) (F (formGraphGrad k 2 u))) := by
    rw [diagonalWeakForm A hA hdiag,diagonalWeakForm A hA hdiag,Fin.sum_univ_three,Fin.sum_univ_three,
      hOff 0 (by decide),hOff 1 (by decide),hOff' 0 (by decide),hOff' 1 (by decide),
      show formGraphGrad l 0 W = _ from transfer_zero_grad hphase r s u,
      show formGraphGrad k 0 Z = _ from transfer_zero_grad hphase.symm (-r) (-s) v,
      hW1,hZ1,hW2,hZ2,physicalFirstChannel_grad hu,physicalFirstChannel_grad hv]
    simp only [map_add,inner_add_right,inner_add_left,map_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal]
    rw [hPair 0,hPair 1,hPair 2]
    simp only [P,Q]
    push_cast
    ring
  have hSym (x : Cell) (i j : Fin 3) : A x i j = A x j i := by
    by_cases hij : i = j
    · subst j; rfl
    · rw [hdiag x i j hij,hdiag x j i (Ne.symm hij)]
  rw [← Inertia.weakForm_conjugate hSym,hg,hf,inner_conj_symm,hU.value,hV.value,hX,hY] at hCross
  simp only [B,H,smoothMul_fieldEntry_ratio A hA h e hs he hfrac,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hCross
  rw [← hPair',← hPair'] at hCross
  change ((Q^2-P^2 : ℝ) : ℂ)*inner ℂ Y (smoothL2Mul e he (C X)) = _
  linear_combination -hCross

end PeriodicAcoustic.Class45

