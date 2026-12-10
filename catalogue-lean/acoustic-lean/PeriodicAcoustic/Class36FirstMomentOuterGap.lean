import PeriodicAcoustic.Class36FirstMomentAnticommutator
import PeriodicAcoustic.Class35SlopeBounds

/-! A first-moment perturbation of the degree-one signed exterior gap.
The center is exactly the zero axial label. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class31 Class35 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem axialProfileMultiplier_add_local (α r : Cell → ℝ) (hα : Continuous α) (hr : Continuous r) :
    axialProfileMultiplier (fun x => α x+r x) (hα.add hr) = axialProfileMultiplier α hα+axialProfileMultiplier r hr := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  simp only [add_apply]
  filter_upwards [fieldEntryCLM_ae (fun x _ _ => α x+r x) (continuous_boundedField (fun _ _ => hα.add hr)) 0 0 f,
    fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 f,
    fieldEntryCLM_ae (fun x _ _ => r x) (continuous_boundedField (fun _ _ => hr)) 0 0 f,
    Lp.coeFn_add (axialProfileMultiplier α hα f) (axialProfileMultiplier r hr f)] with x h₁ h₂ h₃ hsum
  change axialProfileMultiplier (fun x => α x+r x) (hα.add hr) f x = ((α x+r x : ℝ) : ℂ)*f x at h₁
  change axialProfileMultiplier α hα f x = (α x : ℂ)*f x at h₂
  change axialProfileMultiplier r hr f x = (r x : ℂ)*f x at h₃
  rw [h₁,hsum,Pi.add_apply,h₂,h₃,Complex.ofReal_add,add_mul]

private theorem axialAnticommutatorValue_add_local (T U : CellL2 →L[ℂ] CellL2) (v : formGraph 0) :
    axialAnticommutatorValue (T+U) v = axialAnticommutatorValue T v+axialAnticommutatorValue U v := by
  simp only [axialAnticommutatorValue,add_apply,inner_add_right,Complex.add_re]
  ring

private theorem axialRealCrossForm_add_local (T U : CellL2 →L[ℂ] CellL2) (τ : ℝ) (v w : formGraph 0) :
    axialRealCrossForm (T+U) τ v w = axialRealCrossForm T τ v w+axialRealCrossForm U τ v w := by
  simp only [axialRealCrossForm,add_apply,inner_add_right]
  ring

private theorem formGraphGrad_preserves_axialSupport {S : Set ℤ} {v : formGraph 0}
    (hv : AxialL2SupportedOn S (formGraphValue 0 v)) (j : Fin 3) :
    AxialL2SupportedOn S (formGraphGrad 0 j v) := by
  intro n hn
  have h := (mem_formGraph 0 _).mp v.property j n
  change mFourierCoeff (formGraphGrad 0 j v) n = (momentum 0 n j : ℂ)*mFourierCoeff (formGraphValue 0 v) n at h
  rw [h,hv n hn,mul_zero]

private theorem firstHarmonicProfile_degree_one (a : TransverseCell → ℝ) (ha : Continuous a)
    (β : TransverseCell → ℂ) (hβ : Continuous β) : AxialProfileDegree 1 (firstHarmonicProfile a β) := by
  intro n hn
  exact firstHarmonicProfile_fourier_support a ha β hβ n (by intro he; simp [he] at hn)
    (by intro he; simp [he] at hn) (by intro he; simp [he] at hn)

/-- The degree-one baseline signed estimate in the weighted form used
for the actual exterior compression. -/
theorem firstHarmonic_anticommutator_signed_weighted
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    {ε σ : ℝ} (hε₀ : 0 ≤ ε) (hε : ∀ y, ε ≤ a y-2*‖β y‖)
    (hσ : σ = 1 ∨ σ = -1) (v : formGraph 0) (hv : SignedAxialSupport σ v) :
    2*ε*axialMomentumMass v ≤ σ*axialAnticommutatorValue
      (axialProfileMultiplier (firstHarmonicProfile a β) (firstHarmonicProfile_continuous ha hβ)) v := by
  have h := firstHarmonicDerivative_signed_bound a ha β hβ hε₀ hε hσ v hv
  have hMass : absoluteAxialMomentumMass v = axialMomentumMass v := by
    rw [← (hasSum_axialLabelWeightedMass v).tsum_eq]
    rfl
  rw [hMass] at h
  simpa only [axialProfileDerivative,axialAnticommutatorValue,add_apply,ContinuousLinearMap.comp_apply,
    inner_add_right,ContinuousLinearMap.adjoint_inner_right,Complex.add_re] using h

/-- The amount lost from the degree-one exterior margin at imaginary
height `τ`, for a given first-moment envelope of the perturbation. -/
def axialFirstHarmonicPerturbationBudget (τ : ℝ) (e : ℤ → ℝ) : ℝ :=
  τ*axialAnticommutatorFirstMoment e + ∑' j : ℤ, axialOuterCrossEnvelope 0 e j

/-- The exterior signed weak form at the exact zero-mode cutoff, with
an explicit perturbation loss depending on one axial Fourier moment. -/
theorem stationaryFirstHarmonic_perturbation_outerSign_im_lower
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ∀ y, ε ≤ a y-2*‖β y‖)
    (r : Cell → ℝ) (hr : Continuous r) (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hMoment : Summable (fun j : ℤ => (1+|(j : ℝ)|)*e j))
    (hLag : ∀ (i j : ℤ) {f g : CellL2}, AxialL2SupportedOn ({i} : Set ℤ) f →
      AxialL2SupportedOn ({j} : Set ℤ) g → ‖inner ℂ f (axialProfileMultiplier r hr g)‖ ≤ e (i-j)*‖f‖*‖g‖)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField (fun x => firstHarmonicProfile a β x+r x) G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    {u : formGraph 0} (hu : axialBandGraphProjection 0 u = 0) :
    (2*ε*τ-axialFirstHarmonicPerturbationBudget τ e)*axialMomentumMass u ≤
      (inner ℂ (outerAxialSign u) (complexFormPencil (stationaryField (fun x => firstHarmonicProfile a β x+r x) G c) hA E
        (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I)) u)).im := by
  let α₀ := firstHarmonicProfile a β
  let hα₀ := firstHarmonicProfile_continuous ha hβ
  let α : Cell → ℝ := fun x => α₀ x+r x
  let hα : Continuous α := hα₀.add hr
  let T₀ := axialProfileMultiplier α₀ hα₀
  let R := axialProfileMultiplier r hr
  let T := axialProfileMultiplier α hα
  let v := positiveAxialPart u
  let w := negativeAxialPart u
  let K := axialAnticommutatorFirstMoment e
  let C := ∑' j : ℤ, axialOuterCrossEnvelope 0 e j
  have hAdd : T = T₀+R := axialProfileMultiplier_add_local α₀ r hα₀ hr
  have hv := positiveAxialPart_outerSupport hu
  have hw := negativeAxialPart_outerSupport hu
  have hvS : SignedAxialSupport 1 v := (signedAxialSupport_one_iff v).mpr fun n hn => hv n (not_lt.mpr hn)
  have hwS : SignedAxialSupport (-1) w := (signedAxialSupport_neg_one_iff w).mpr fun n hn => hw n (not_lt.mpr hn)
  have hpB := firstHarmonic_anticommutator_signed_weighted a ha β hβ hε₀ hε (Or.inl rfl) v hvS
  have hnB := firstHarmonic_anticommutator_signed_weighted a ha β hβ hε₀ hε (Or.inr rfl) w hwS
  simp only [one_mul] at hpB
  simp only [neg_one_mul] at hnB
  have hP := axial_anticommutator_abs_le_first_moment R e he hMoment hLag
    (fun i hi => (show 0 < i from hi).ne') hv
  have hN := axial_anticommutator_abs_le_first_moment R e he hMoment hLag
    (fun i hi => (show i < 0 from hi).ne) hw
  have hpR : -(K*axialMomentumMass v) ≤ axialAnticommutatorValue R v :=
    (neg_le_neg hP).trans (neg_abs_le _)
  have hnR : -(K*axialMomentumMass w) ≤ -axialAnticommutatorValue R w :=
    neg_le_neg ((le_abs_self _).trans hN)
  have hD : (2*ε-K)*(axialMomentumMass v+axialMomentumMass w) ≤
      axialAnticommutatorValue T v-axialAnticommutatorValue T w := by
    rw [hAdd,axialAnticommutatorValue_add_local,axialAnticommutatorValue_add_local]
    change 2*ε*axialMomentumMass v ≤ axialAnticommutatorValue T₀ v at hpB
    change 2*ε*axialMomentumMass w ≤ -axialAnticommutatorValue T₀ w at hnB
    calc
      _ = 2*ε*axialMomentumMass v+2*ε*axialMomentumMass w-(K*axialMomentumMass v)-(K*axialMomentumMass w) := by ring
      _ ≤ _ := by linarith only [hpB,hnB,hpR,hnR]
  have hBaseCross : axialRealCrossForm T₀ τ v w = 0 := by
    have hdegree := firstHarmonicProfile_degree_one a ha β hβ
    have hsep := positive_negative_outer_axial_separation 1 0 (by decide)
    have hGrad := axialProfileMultiplier_inner_eq_zero_of_separated_support hα₀ hdegree
      (formGraphGrad_preserves_axialSupport hv 0) (formGraphGrad_preserves_axialSupport hw 0) hsep
    have hVal := axialProfileMultiplier_inner_eq_zero_of_separated_support hα₀ hdegree hv hw hsep
    change (inner ℂ (formGraphGrad 0 0 v) (T₀ (formGraphGrad 0 0 w))) = 0 at hGrad
    change (inner ℂ (formGraphValue 0 v) (T₀ (formGraphValue 0 w))) = 0 at hVal
    rw [axialRealCrossForm,hGrad,hVal,mul_zero,sub_self]
  have hFirst : Summable (fun j : ℤ => |(j : ℝ)| * e j) := by
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (he j)) _ hMoment
    intro j
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (he j)
  have hτ : τ ≤ ((0 : ℕ) : ℝ)+1 := by simpa only [Nat.cast_zero,zero_add] using hτ₁
  have hCross := axialRealCrossForm_le_of_lagEnvelope e he hLag hτ₀ hτ
    (summable_axialOuterCrossEnvelope e he hFirst 0) hv hw
  have hIm : -(C*(axialMomentumMass v+axialMomentumMass w)) ≤ 2*(axialRealCrossForm T τ v w).im := by
    rw [hAdd,axialRealCrossForm_add_local,hBaseCross,zero_add]
    have hi := (neg_le_abs (axialRealCrossForm R τ v w).im).trans (Complex.abs_im_le_norm (axialRealCrossForm R τ v w))
    change ‖axialRealCrossForm R τ v w‖ ≤ C*(axialMomentumMass v+axialMomentumMass w)/2 at hCross
    linarith only [hi,hCross]
  rw [axialMomentumMass_outer_parts_add hu]
  change (2*ε*τ-(τ*K+C))*(axialMomentumMass v+axialMomentumMass w) ≤ _
  rw [stationaryField_outerSign_im_eq_diagonals_add_cross α hα G hG b c hA hB E τ hu,
    stationaryField_linkedPencil_im_diagonal α hα G hG b c hA hB E τ,
    stationaryField_linkedPencil_im_diagonal α hα G hG b c hA hB E τ]
  calc
    _ = τ*((2*ε-K)*(axialMomentumMass v+axialMomentumMass w))-C*(axialMomentumMass v+axialMomentumMass w) := by ring
    _ ≤ τ*(axialAnticommutatorValue T v-axialAnticommutatorValue T w)+2*(axialRealCrossForm T τ v w).im :=
      add_le_add (mul_le_mul_of_nonneg_left hD hτ₀) hIm
    _ = _ := by unfold axialAnticommutatorValue; ring

/-- If the first-moment perturbation consumes at most half the reference
margin, the signed physical `L²` coefficient is linear in `τ`. -/
theorem stationaryFirstHarmonic_perturbation_outerSign_physical_lower
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ∀ y, ε ≤ a y-2*‖β y‖)
    (r : Cell → ℝ) (hr : Continuous r) (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hMoment : Summable (fun j : ℤ => (1+|(j : ℝ)|)*e j))
    (hLag : ∀ (i j : ℤ) {f g : CellL2}, AxialL2SupportedOn ({i} : Set ℤ) f →
      AxialL2SupportedOn ({j} : Set ℤ) g → ‖inner ℂ f (axialProfileMultiplier r hr g)‖ ≤ e (i-j)*‖f‖*‖g‖)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField (fun x => firstHarmonicProfile a β x+r x) G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hsmall : axialFirstHarmonicPerturbationBudget τ e ≤ ε*τ)
    {u : formGraph 0} (hu : axialBandGraphProjection 0 u = 0) :
    (2*Real.pi*ε*τ)*‖formGraphValue 0 u‖^2 ≤
      (inner ℂ (outerAxialSign u) (complexFormPencil (stationaryField (fun x => firstHarmonicProfile a β x+r x) G c) hA E
        (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I)) u)).im := by
  have h := stationaryFirstHarmonic_perturbation_outerSign_im_lower a ha β hβ hε₀ hε r hr e he hMoment hLag
    G hG b c hA hB E hτ₀ hτ₁ hu
  have hm : 2*Real.pi*‖formGraphValue 0 u‖^2 ≤ axialMomentumMass u := by
    simpa only [Nat.cast_zero,zero_add,mul_one] using axialMomentumMass_lower_of_axialBandGraphProjection_eq_zero hu
  have hm₀ := (show 0 ≤ 2*Real.pi*‖formGraphValue 0 u‖^2 by positivity).trans hm
  have hcoef : ε*τ ≤ 2*ε*τ-axialFirstHarmonicPerturbationBudget τ e := by linarith only [hsmall]
  calc
    _ = (ε*τ)*(2*Real.pi*‖formGraphValue 0 u‖^2) := by ring
    _ ≤ (ε*τ)*axialMomentumMass u := mul_le_mul_of_nonneg_left hm (mul_nonneg hε₀ hτ₀)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcoef hm₀).trans h

end PeriodicAcoustic.Class37
