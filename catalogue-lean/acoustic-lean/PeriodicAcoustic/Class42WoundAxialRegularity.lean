import PeriodicAcoustic.Class42WoundTranslation

/-! Shifted weak solutions have an additional axial derivative in the
form domain when the only axially varying entry is the axial entry and
its axial increments are uniformly Lipschitz. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace Topology

namespace PeriodicAcoustic.Class42

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

private def graphSize {k : Phase} (u : FormVector k) : ℝ := ‖(formGraphEquiv k).symm u‖

private theorem graphSize_sq {k : Phase} (u : FormVector k) :
    graphSize u ^ 2 = ‖u.val‖ ^ 2 + ∑ j, ‖u.grad j‖ ^ 2 := by
  simpa only [graphSize,Equiv.apply_symm_apply] using
    formGraph_norm_sq k ((formGraphEquiv k).symm u)

private theorem val_le_graphSize {k : Phase} (u : FormVector k) : ‖u.val‖ ≤ graphSize u := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖u.val‖ ^ 2 ≤ graphSize u ^ 2
  rw [graphSize_sq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem grad_le_graphSize {k : Phase} (u : FormVector k) (j : Fin 3) :
    ‖u.grad j‖ ≤ graphSize u := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖u.grad j‖ ^ 2 ≤ graphSize u ^ 2
  rw [graphSize_sq]
  exact (Finset.single_le_sum (fun i _ => sq_nonneg ‖u.grad i‖)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left (sq_nonneg _))

private theorem shifted_coercive {A : Field} (hA : BoundedField A) {a : ℝ}
    (hell : RealElliptic A a) {k : Phase} (u : FormVector k) :
    min 1 a * graphSize u ^ 2 ≤ (weakForm A u u + inner ℂ u.val u.val).re := by
  have hnorm := formGraph_kinetic_norm k ((formGraphEquiv k).symm u)
  change graphSize u ^ 2 = ‖u.val‖ ^ 2 + kinetic k (mFourierCoeff u.val) at hnorm
  have hkin : 0 ≤ kinetic k (mFourierCoeff u.val) :=
    tsum_nonneg fun n => mul_nonneg (modeWeight_nonneg k n) (sq_nonneg _)
  have hm : min 1 a * ‖u.val‖ ^ 2 ≤ ‖u.val‖ ^ 2 := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) a) (sq_nonneg ‖u.val‖)
  have hi : (inner ℂ u.val u.val).re = ‖u.val‖ ^ 2 := by
    change RCLike.re (inner ℂ u.val u.val) = _
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) u.val).symm
  rw [hnorm,mul_add,Complex.add_re,hi,add_comm]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hkin).trans (weakForm_floor hA hell u)) hm

private theorem graphSize_le_of_weak_shift {A : Field} (hA : BoundedField A) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic A a) {k : Phase} (f : CellL2) (u : FormVector k)
    (hu : ∀ v : FormVector k, weakForm A v u + inner ℂ v.val u.val = inner ℂ v.val f) :
    graphSize u ≤ ‖f‖ / min 1 a := by
  have hc : 0 < min 1 a := lt_min zero_lt_one ha
  have hs := shifted_coercive hA hell u
  rw [hu] at hs
  have h := hs.trans ((Complex.re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (val_le_graphSize u) (norm_nonneg _))))
  by_cases hz : 0 < graphSize u
  · apply (le_div_iff₀ hc).mpr
    exact le_of_mul_le_mul_right (by nlinarith only [h]) hz
  · exact (le_of_not_gt hz).trans (div_nonneg (norm_nonneg _) hc.le)

private def subtractForm {k : Phase} (u v : FormVector k) : FormVector k where
  val := u.val - v.val
  grad j := u.grad j - v.grad j
  grad_coeff j n := by
    simp_rw [← coefficientCLM_apply]
    simp only [map_sub,coefficientCLM_apply,u.grad_coeff,v.grad_coeff,mul_sub]

private theorem weakForm_subtract_right {A : Field} (hA : BoundedField A) {k : Phase}
    (w u v : FormVector k) : weakForm A w (subtractForm u v) = weakForm A w u - weakForm A w v := by
  rw [weakForm_eq_fieldEntryCLM A hA,weakForm_eq_fieldEntryCLM A hA,weakForm_eq_fieldEntryCLM A hA]
  simp only [subtractForm,map_sub,inner_sub_right,Finset.sum_sub_distrib]

private theorem potentialOperator_apply_le (d : Cell → ℝ) (hd : BoundedPotential d)
    (B : ℝ) (hB : ∀ᵐ x : Cell ∂volume, |d x| ≤ B) (u : CellL2) : ‖potentialOperator d hd u‖ ≤ B*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [potentialOperator_ae _ _ u,hB] with x hx hb
  rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- It is enough to control only the axial 00 coefficient under axial
translations, with all other coefficients invariant in that direction. -/
def AxialEntryLipschitz (A : Field) (L : ℝ) : Prop :=
  ∀ t : ℝ, ∀ x : Cell,
    |A (x + coordinateShift 0 t) 0 0 - A x 0 0| ≤ L*|t| ∧
      ∀ i j, ¬ (i = 0 ∧ j = 0) → A (x + coordinateShift 0 t) i j = A x i j

/-- For each axial translation, the entry increment and invariance
conditions hold almost everywhere. The exceptional set may depend on
the translation. -/
def AxialEntryAELipschitz (A : Field) (L : ℝ) : Prop :=
  ∀ t : ℝ, ∀ᵐ x : Cell ∂volume,
    |A (x + coordinateShift 0 t) 0 0 - A x 0 0| ≤ L*|t| ∧
      ∀ i j, ¬ (i = 0 ∧ j = 0) → A (x + coordinateShift 0 t) i j = A x i j

theorem AxialEntryLipschitz.ae {A : Field} {L : ℝ} (h : AxialEntryLipschitz A L) :
    AxialEntryAELipschitz A L :=
  fun t => Eventually.of_forall (h t)

theorem axialScalar_increment_le_of_deriv_le (g : Cell → ℝ) (L : ℝ)
    (hg : SmoothPeriodicScalar (fun x => (g x : ℂ)))
    (hDeriv : ∀ x, ‖coordinateDeriv 0 (fun z => (g z : ℂ)) x‖ ≤ L) :
    ∀ (t : ℝ) (x : Cell), |g (x+coordinateShift 0 t)-g x| ≤ L*|t| := by
  intro t x
  have hd (s : ℝ) := hg.hasDerivAt_translate x 0 s
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := univ) (x := (0:ℝ)) (y := t)
    (C := L) (fun s _ => (hd s).differentiableAt)
    (fun s _ => by rw [(hd s).deriv]; exact hDeriv _)
    convex_univ (mem_univ 0) (mem_univ t)
  simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    coordinateShift_zero,add_zero,sub_zero] using h

/-- A bound on the ordinary axial derivative gives the increment
budget. No transverse derivative enters this estimate. -/
theorem axialEntryLipschitz_of_axial_deriv_le (A : Field) (L : ℝ)
    (hf : SmoothPeriodicScalar (fun x => (A x 0 0 : ℂ)))
    (hDeriv : ∀ x, ‖coordinateDeriv 0 (fun z => (A z 0 0 : ℂ)) x‖ ≤ L)
    (hStatic : ∀ t : ℝ, ∀ x : Cell, ∀ i j, ¬ (i = 0 ∧ j = 0) →
      A (x+coordinateShift 0 t) i j = A x i j) :
    AxialEntryLipschitz A L := by
  intro t x
  exact ⟨axialScalar_increment_le_of_deriv_le _ L hf hDeriv t x,hStatic t x⟩

private theorem translated_boundedField {A : Field} (hA : BoundedField A) (y : Cell) :
    BoundedField (fun x => A (x+y)) := by
  let hy : MeasurePreserving (fun x : Cell => x+y) volume volume :=
    measurePreserving_add_right volume y
  refine ⟨fun i j => (hA.measurable i j).comp_quasiMeasurePreserving hy.quasiMeasurePreserving,?_⟩
  obtain ⟨B,hB⟩ := hA.bound
  exact ⟨B,fun i j => hy.quasiMeasurePreserving.ae (hB i j)⟩

private theorem graphSize_axialIncrement_le {A : Field} (hA : BoundedField A) {a L : ℝ}
    (ha : 0 < a) (hell : RealElliptic A a) (hL : 0 ≤ L) (hAL : AxialEntryAELipschitz A L)
    {k : Phase} (f : CellL2) (u : FormVector k)
    (hu : ∀ v : FormVector k, weakForm A v u + inner ℂ v.val u.val = inner ℂ v.val f)
    (t : ℝ) :
    graphSize (subtractForm (axialTranslateForm t u) u) ≤
      |t| * ((1+L/min 1 a)/min 1 a)*‖f‖ := by
  let y := coordinateShift 0 t
  let B : Field := fun x => A (x+y)
  let hB := translated_boundedField hA y
  let d : Cell → ℝ := fun x => B x 0 0 - A x 0 0
  have hd : BoundedPotential d :=
    ⟨(hB.measurable 0 0).sub (hA.measurable 0 0),⟨L*|t|,(hAL t).mono fun _ hx => hx.1⟩⟩
  have hReplace : ∀ᵐ x : Cell ∂volume, ∀ i j : Fin 3,
      B x i j = A x i j + if i = 0 ∧ j = 0 then d x else 0 := by
    filter_upwards [hAL t] with x hx
    intro i j
    by_cases hij : i = 0 ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := hij
      simp only [d,ite_true,and_self,add_sub_cancel]
    · simp only [ite_eq_right hij,add_zero]
      exact hx.2 i j hij
  let U := axialTranslateForm t u
  let w := subtractForm U u
  have he := weakShift_axialTranslate A t hB f u hu w
  have he' : weakForm B w U + inner ℂ w.val U.val = inner ℂ w.val (axialShift k t f) := he
  have hEq : weakForm A w w + inner ℂ w.val w.val =
      inner ℂ w.val (axialShift k t f-f) -
        inner ℂ (w.grad 0) (potentialOperator d hd (U.grad 0)) := by
    change weakForm A w (subtractForm U u) + inner ℂ w.val w.val = _
    rw [weakForm_subtract_right hA w U u]
    change _ + inner ℂ w.val (U.val-u.val) = _
    rw [inner_sub_right]
    calc
      _ = (weakForm B w U + inner ℂ w.val U.val) -
          (weakForm A w u + inner ℂ w.val u.val) -
          inner ℂ (w.grad 0) (potentialOperator d hd (U.grad 0)) := by
        rw [weakForm_axialReplacement_ae A B hA hB d hd hReplace w U]
        abel
      _ = _ := by rw [he',hu w,inner_sub_right]
  have h := shifted_coercive hA hell w
  rw [hEq] at h
  have hForce : ‖inner ℂ w.val (axialShift k t f-f)‖ ≤ (|t| * graphSize w)*‖f‖ := by
    rw [inner_sub_right,axialShift_neg_adjoint,← inner_sub_left]
    apply (norm_inner_le_norm _ _).trans
    have hs := axialShift_sub_le k (-t) w
    rw [abs_neg] at hs
    exact mul_le_mul_of_nonneg_right
      (hs.trans (mul_le_mul_of_nonneg_left (grad_le_graphSize w 0) (abs_nonneg _))) (norm_nonneg _)
  have hU : ‖U.grad 0‖ ≤ ‖f‖ / min 1 a := by
    rw [axialTranslateForm_grad,axialShift_norm]
    exact (grad_le_graphSize u 0).trans (graphSize_le_of_weak_shift hA ha hell f u hu)
  have hp : ‖inner ℂ (w.grad 0) (potentialOperator d hd (U.grad 0))‖ ≤
      graphSize w*(L*|t| * (‖f‖/min 1 a)) := by
    apply (norm_inner_le_norm _ _).trans
    exact mul_le_mul (grad_le_graphSize w 0)
      ((potentialOperator_apply_le d hd (L*|t|) ((hAL t).mono fun _ hx => hx.1) _).trans
        (mul_le_mul_of_nonneg_left hU (mul_nonneg hL (abs_nonneg _)))) (norm_nonneg _) (norm_nonneg _)
  have ht := h.trans ((Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add hForce hp)))
  have hc : 0 < min 1 a := lt_min zero_lt_one ha
  by_cases hwp : 0 < graphSize w
  · change graphSize w ≤ _
    rw [show |t| * ((1+L/min 1 a)/min 1 a)*‖f‖ =
        ((|t| * ‖f‖)+(L*|t| * (‖f‖/min 1 a)))/min 1 a by ring]
    apply (le_div_iff₀ hc).mpr
    exact le_of_mul_le_mul_right (by nlinarith only [ht]) hwp
  · exact (le_of_not_gt hwp).trans (by positivity)

/-- Uniform ellipticity and a Lipschitz budget only in the axial
coordinate imply the original weak resolvent's axial graph estimate. -/
theorem axialResolventRegularity_of_axialEntryAELipschitz {A : Field} (hA : BoundedField A)
    {a L : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (hL : 0 ≤ L)
    (hAL : AxialEntryAELipschitz A L) :
    ∀ (k : Phase) (f : CellL2) (u : FormVector k),
      (∀ v : FormVector k, weakForm A v u + inner ℂ v.val u.val = inner ℂ v.val f) →
      ∃ w : FormVector k, w.val = u.grad 0 ∧
        ‖w.val‖ ≤ ((1+L/min 1 a)/min 1 a)*‖f‖ ∧
        ∀ j, ‖w.grad j‖ ≤ ((1+L/min 1 a)/min 1 a)*‖f‖ := by
  intro k f u hu
  let C := (1+L/min 1 a)/min 1 a
  let B := C*‖f‖
  have hc : 0 < min 1 a := lt_min zero_lt_one ha
  have hC : 0 ≤ C := div_nonneg (by positivity) hc.le
  have hB : 0 ≤ B := mul_nonneg hC (norm_nonneg _)
  have hIncr (t : ℝ) (j : Fin 3) :
      ‖axialShift k t (u.grad j) - u.grad j‖ ≤ |t| * B := by
    let w := subtractForm (axialTranslateForm t u) u
    have h := (grad_le_graphSize w j).trans (graphSize_axialIncrement_le hA ha hell hL hAL f u hu t)
    change ‖(axialTranslateForm t u).grad j-u.grad j‖ ≤ |t| * C * ‖f‖ at h
    rw [axialTranslateForm_grad,mul_assoc] at h
    exact h
  let coeff (j : Fin 3) (n : Index) : ℂ :=
    (momentum k n j : ℂ)*mFourierCoeff (u.grad 0) n
  have hPartial (j : Fin 3) (S : Finset Index) : ∑ n ∈ S, ‖coeff j n‖^2 ≤ B^2 := by
    let g (t : ℝ) : CellL2 := ((t⁻¹ : ℝ) : ℂ) • (axialShift k t (u.grad j) - u.grad j)
    have hg (t : ℝ) (ht : t ≠ 0) : ‖g t‖ ≤ B := by
      simp only [g,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_inv]
      have htt : |t| ≠ 0 := abs_ne_zero.mpr ht
      exact (mul_le_mul_of_nonneg_left (hIncr t j) (by positivity)).trans_eq
        (by rw [← mul_assoc,inv_mul_cancel₀ htt,one_mul])
    have hT (n : Index) : Tendsto (fun t => ‖mFourierCoeff (g t) n‖^2)
        (𝓝[≠] (0:ℝ)) (𝓝 (‖coeff j n‖^2)) := by
      have hl := ((axialDifferenceCoeff_tendsto k (u.grad j) n).norm).pow 2
      have hEq : ((momentum k n 0 : ℂ)*Complex.I)*mFourierCoeff (u.grad j) n =
          Complex.I * coeff j n := by
        simp only [coeff,u.grad_coeff]
        ring
      rw [hEq,norm_mul,Complex.norm_I,one_mul] at hl
      exact hl
    apply le_of_tendsto (tendsto_finsetSum _ (fun n _ => hT n))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hsum := (hasSum_sq_mFourierCoeff (g t)).summable.sum_le_tsum S (fun n _ => sq_nonneg _)
    change _ ≤ mass (mFourierCoeff (g t)) at hsum
    rw [mass_eq_norm] at hsum
    exact hsum.trans ((sq_le_sq₀ (norm_nonneg _) hB).mpr (hg t (by simpa using ht)))
  have hsum (j : Fin 3) : Summable (fun n => ‖coeff j n‖^2) :=
    summable_of_sum_le (fun n => sq_nonneg ‖coeff j n‖) (hPartial j)
  let w := formVectorOfFourier k (mFourierCoeff (u.grad 0))
    (hasSum_sq_mFourierCoeff (u.grad 0)).summable hsum
  have hw : w.val = u.grad 0 := by
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    simp only [mFourierBasis_repr,w,formVectorOfFourier_val_coeff]
  refine ⟨w,hw,?_,?_⟩
  · rw [hw]
    refine (grad_le_graphSize u 0).trans ((graphSize_le_of_weak_shift hA ha hell f u hu).trans ?_)
    change ‖f‖/min 1 a ≤ B
    have hsmall : 1 ≤ 1+L/min 1 a := le_add_of_nonneg_right (div_nonneg hL hc.le)
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [one_div,C] using div_le_div_of_nonneg_right hsmall hc.le) (norm_nonneg _)
  · intro j
    apply (sq_le_sq₀ (norm_nonneg _) hB).mp
    rw [← mass_eq_norm (w.grad j)]
    simp only [mass,w,formVectorOfFourier_grad_coeff]
    exact (hsum j).tsum_le_of_sum_le (hPartial j)

/-- Pointwise axial Lipschitz bounds give the same graph estimate. -/
theorem axialResolventRegularity_of_axialEntryLipschitz {A : Field} (hA : BoundedField A)
    {a L : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (hL : 0 ≤ L)
    (hAL : AxialEntryLipschitz A L) :
    ∀ (k : Phase) (f : CellL2) (u : FormVector k),
      (∀ v : FormVector k, weakForm A v u + inner ℂ v.val u.val = inner ℂ v.val f) →
      ∃ w : FormVector k, w.val = u.grad 0 ∧
        ‖w.val‖ ≤ ((1+L/min 1 a)/min 1 a)*‖f‖ ∧
        ∀ j, ‖w.grad j‖ ≤ ((1+L/min 1 a)/min 1 a)*‖f‖ :=
  axialResolventRegularity_of_axialEntryAELipschitz hA ha hell hL hAL.ae

end PeriodicAcoustic.Class42
