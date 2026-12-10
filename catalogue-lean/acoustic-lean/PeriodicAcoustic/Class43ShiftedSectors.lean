import PeriodicAcoustic.Class43StationaryBottom
import PeriodicAcoustic.PhasePeriodicity

/-! Shifted transverse sectors in the zero-axial-phase comparison of Class 43. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem sectorL2_ext {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) :
    f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

/-- Parseval grouped by the first Fourier coordinate. -/
theorem axialL2Projection_inner_hasSum (f g : CellL2) :
    HasSum (fun r : ℤ => inner ℂ (axialL2Projection r f) (axialL2Projection r g))
      (inner ℂ f g) := by
  have parseval (f g : CellL2) : HasSum (fun n => conj (mFourierCoeff f n) *
      mFourierCoeff g n) (inner ℂ f g) := by
    simpa only [L2.inner_def,RCLike.inner_apply'] using hasSum_prod_mFourierCoeff f g
  apply ((parseval f g).tsum_fiberwise (fun n => n 0)).congr_fun
  intro r
  rw [← (parseval (axialL2Projection r f) (axialL2Projection r g)).tsum_eq,
    tsum_subtype ((fun n : Index => n 0) ⁻¹' {r}) (fun n => conj (mFourierCoeff f n)*mFourierCoeff g n)]
  apply tsum_congr
  intro n
  by_cases hn : n 0 = r <;> simp [axialL2Projection_coeff,Set.indicator,hn]

/-- For an operator preserving the axial slices, the diagonal quadratic
form sums the corresponding quadratic forms of the individual slices. -/
theorem axialL2Projection_operator_inner_hasSum (T : CellL2 →L[ℂ] CellL2)
    (hT : ∀ r f, T (axialL2Projection r f) = axialL2Projection r (T f)) (f g : CellL2) :
    HasSum (fun r : ℤ => inner ℂ (axialL2Projection r f) (T (axialL2Projection r g)))
      (inner ℂ f (T g)) := by
  simpa only [hT] using axialL2Projection_inner_hasSum f (T g)

namespace Class43

/-- Projection of a shifted Sobolev vector onto a fixed axial label. -/
def axialFormProjection {k : Phase} (r : ℤ) (u : FormVector k) : FormVector k :=
  formGraphEquiv k (axialProjectionAt k r ((formGraphEquiv k).symm u))

@[simp] theorem axialFormProjection_value {k : Phase} (r : ℤ) (u : FormVector k) :
    (axialFormProjection r u).val = axialL2Projection r u.val :=
  axialProjection_value k r ((formGraphEquiv k).symm u)

@[simp] theorem axialFormProjection_gradient {k : Phase} (r : ℤ) (u : FormVector k)
    (j : Fin 3) :
    (axialFormProjection r u).grad j = axialL2Projection r (u.grad j) :=
  axialProjection_grad k r ((formGraphEquiv k).symm u) j

theorem axialFormProjection_first_gradient {k : Phase} (r : ℤ) (u : FormVector k) :
    (axialFormProjection r u).grad 0 =
      ((2*Real.pi*r+k 0 : ℝ) : ℂ) • (axialFormProjection r u).val :=
  axialProjection_first_grad k r ((formGraphEquiv k).symm u)

private theorem horizontalField_axiallyInvariant
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) :
    AxiallyInvariant (stationaryField (fun _ => 0) G c) := by
  apply axiallyInvariant_of_independent
  intro x y h
  have ht : transversePoint x = transversePoint y := by
    funext j
    exact h _ (Fin.succ_ne_zero j)
  funext i j
  simp [stationaryField,ht]

/-- The horizontal form has no off-diagonal couplings between different
axial labels. This equality includes the full infinite series. -/
theorem stationaryHorizontalForm_axial_hasSum {k : Phase}
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (v u : FormVector k) :
    HasSum (fun r : ℤ => weakForm (stationaryField (fun _ => 0) G c)
      (axialFormProjection r v) (axialFormProjection r u))
      (weakForm (stationaryField (fun _ => 0) G c) v u) := by
  let A := stationaryField (fun _ => 0) G c
  let hA := continuous_boundedField (stationaryField_continuous (fun _ => 0) G c continuous_const hG)
  simp_rw [weakForm_eq_fieldEntryCLM _ hA]
  apply hasSum_sum
  intro i _
  apply hasSum_sum
  intro j _
  simpa only [axialFormProjection_gradient] using axialL2Projection_operator_inner_hasSum
    (fieldEntryCLM A hA i j)
    (fieldEntryCLM_commutes_axial A hA (horizontalField_axiallyInvariant G c) i j)
    (v.grad i) (u.grad j)

/-- A bounded potential independent of the axial variable splits in the
same way as the horizontal form. -/
theorem transversePotential_axial_hasSum (V : Cell → ℝ) (hV : BoundedPotential V)
    (hVax : AxiallyInvariant (fun x _ _ => V x)) (f g : CellL2) :
    HasSum (fun r : ℤ => inner ℂ (axialL2Projection r f)
      (potentialOperator V hV (axialL2Projection r g))) (inner ℂ f (potentialOperator V hV g)) := by
  unfold potentialOperator
  apply axialL2Projection_operator_inner_hasSum
  exact fieldEntryCLM_commutes_axial _ _ hVax 0 0

/-- The transverse phase of the horizontal form in axial label `r`. -/
def shiftedTransversePhase (b c : Fin 2 → ℝ) (r : ℤ) : Fin 2 → ℝ :=
  fun j => b j+c j*(2*Real.pi*r)

private def removeAxialLabel (r : ℤ) : Index := Fin.cases (-r) (fun _ => 0)

private def horizontalSectorGrad (b c : Fin 2 → ℝ) (r : ℤ)
    (u : FormVector (linkedPhase b c 0)) (j : Fin 2) : CellL2 :=
  (axialFormProjection r u).grad j.succ +
    ((c j*(2*Real.pi*r) : ℝ) : ℂ) • (axialFormProjection r u).val

/-- Remove the axial character from a sector and absorb its constant
horizontal momentum into the transverse phase. -/
def shiftedAxialGauge (b c : Fin 2 → ℝ) (r : ℤ) (u : FormVector (linkedPhase b c 0)) :
    FormVector (linkedPhase (shiftedTransversePhase b c r) 0 0) where
  val := charMul (removeAxialLabel r) (axialFormProjection r u).val
  grad := Fin.cases 0 (fun j => charMul (removeAxialLabel r) (horizontalSectorGrad b c r u j))
  grad_coeff j n := by
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Fin.cases_zero, ← coefficientCLM_apply n (0 : CellL2), map_zero,
        charMul_coeff, axialFormProjection_value, axialL2Projection_coeff]
      by_cases hn : n 0 = 0
      · simp [momentum,hn]
      · have hz : (n-removeAxialLabel r) 0 ≠ r := by
          simpa [removeAxialLabel] using hn
        rw [ite_eq_right hz,mul_zero]
    · simp only [Fin.cases_succ,charMul_coeff,horizontalSectorGrad]
      rw [← coefficientCLM_apply (n-removeAxialLabel r),map_add,map_smul]
      simp only [coefficientCLM_apply, axialFormProjection_gradient, axialFormProjection_value,
        smul_eq_mul]
      rw [← axialFormProjection_gradient, ← axialFormProjection_value,
        (axialFormProjection r u).grad_coeff,← add_mul]
      congr 1
      simp only [momentum,Pi.sub_apply,removeAxialLabel,Fin.cases_succ,sub_zero,linkedPhase,
        shiftedTransversePhase,Complex.ofReal_add,Complex.ofReal_mul]
      push_cast
      ring

theorem shiftedAxialGauge_coeff_eq_zero (b c : Fin 2 → ℝ) (r : ℤ)
    (u : FormVector (linkedPhase b c 0)) (n : Index) (hn : n 0 ≠ 0) :
    mFourierCoeff (shiftedAxialGauge b c r u).val n = 0 := by
  change mFourierCoeff (charMul (removeAxialLabel r) (axialFormProjection r u).val) n = 0
  rw [charMul_coeff,axialFormProjection_value,axialL2Projection_coeff,ite_eq_right]
  simpa [removeAxialLabel] using hn

private theorem character_abs (g : Index) (x : Cell) : ‖mFourier g x‖ = 1 := by
  simp only [mFourier,fourier_apply,ContinuousMap.coe_mk,norm_prod,Circle.norm_coe,Finset.prod_const_one]

private theorem charMul_norm_ae (g : Index) (f : CellL2) :
    ∀ᵐ x : Cell ∂volume, ‖charMul g f x‖ = ‖f x‖ := by
  filter_upwards [charMul_ae g f] with x hx
  rw [hx,norm_mul,character_abs,one_mul]

theorem shiftedAxialGauge_mass (b c : Fin 2 → ℝ) (r : ℤ) (u : FormVector (linkedPhase b c 0)) :
    ‖(shiftedAxialGauge b c r u).val‖^2 = ‖(axialFormProjection r u).val‖^2 := by
  let f := (axialFormProjection r u).val
  let g := charMul (removeAxialLabel r) f
  change ‖g‖^2 = ‖f‖^2
  rw [← mass_eq_norm g,← mass_eq_norm f,mass_fourierCoeff,mass_fourierCoeff]
  apply integral_congr_ae
  filter_upwards [charMul_norm_ae (removeAxialLabel r) f] with x hx
  rw [hx]

theorem shiftedAxialGauge_potential (b c : Fin 2 → ℝ) (r : ℤ)
    (u : FormVector (linkedPhase b c 0)) (V : Cell → ℝ) (hV : BoundedPotential V) :
    (inner ℂ (shiftedAxialGauge b c r u).val (potentialOperator V hV
      (shiftedAxialGauge b c r u).val)).re =
    (inner ℂ (axialFormProjection r u).val (potentialOperator V hV
      (axialFormProjection r u).val)).re := by
  let f := (axialFormProjection r u).val
  let g := charMul (removeAxialLabel r) f
  change (inner ℂ g (potentialOperator V hV g)).re = (inner ℂ f (potentialOperator V hV f)).re
  rw [(potentialOperator_re_eq_weighted_integral V hV g).2,
    (potentialOperator_re_eq_weighted_integral V hV f).2]
  apply integral_congr_ae
  filter_upwards [charMul_norm_ae (removeAxialLabel r) f] with x hx
  rw [hx]

private theorem horizontalPairing (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (x : Cell) (f g : Fin 3 → ℂ) :
    pairing (stationaryField (fun _ => 0) G c) x f g =
      ∑ i, ∑ j, (G (transversePoint x) i j : ℂ) *
        inner ℂ (f i.succ+(c i : ℂ)*f 0) (g j.succ+(c j : ℂ)*g 0) := by
  have h₁ : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h₂ : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  simp only [pairing,stationaryField,horizontalLift,Fin.sum_univ_three,Fin.sum_univ_two,h₁,h₂,
    Fin.cases_zero,Fin.cases_succ,ite_self,zero_add,ite_true,RCLike.inner_apply,Complex.ofReal_add,
    Complex.ofReal_mul,map_add,map_mul,Complex.conj_ofReal]
  norm_num
  ring

private theorem shiftedAxialGauge_grad_ae (b c : Fin 2 → ℝ) (r : ℤ)
    (u : FormVector (linkedPhase b c 0)) (j : Fin 2) :
    ∀ᵐ x : Cell ∂volume, (shiftedAxialGauge b c r u).grad j.succ x =
      mFourier (removeAxialLabel r) x * ((axialFormProjection r u).grad j.succ x +
        (c j : ℂ)*(axialFormProjection r u).grad 0 x) := by
  let f := axialFormProjection r u
  let J := removeAxialLabel r
  let a : ℂ := (2*Real.pi*r : ℝ)
  have hg : ∀ᵐ x ∂(volume : Measure Cell), f.grad 0 x = a * f.val x := by
    have he : f.grad 0 = a • f.val := by
      simpa only [linkedPhase_zero_coordinate, add_zero] using axialFormProjection_first_gradient r u
    rw [he]
    exact Lp.coeFn_smul a f.val
  filter_upwards [charMul_ae J (horizontalSectorGrad b c r u j), hg,
    Lp.coeFn_add (f.grad j.succ) (((c j : ℂ)*a) • f.val),
    Lp.coeFn_smul ((c j : ℂ)*a) f.val] with x hx hx0 hxadd hxsmul
  change charMul J (horizontalSectorGrad b c r u j) x =
    mFourier J x * (f.grad j.succ x + (c j : ℂ)*f.grad 0 x)
  rw [hx,hx0]
  simp only [horizontalSectorGrad]
  rw [Complex.ofReal_mul]
  change mFourier J x*((f.grad j.succ+((c j : ℂ)*a) • f.val : CellL2) x) = _
  rw [hxadd,Pi.add_apply,hxsmul,Pi.smul_apply,smul_eq_mul]
  ring

private theorem inner_charMul_point (J : Index) (x : Cell) (z w : ℂ) :
    inner ℂ (mFourier J x*z) (mFourier J x*w) = inner ℂ z w := by
  rw [← smul_eq_mul,← smul_eq_mul,inner_smul_left,inner_smul_right]
  rw [← mul_assoc,← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,character_abs]
  simp

/-- The exact weak pairing on each axial sector becomes the transverse
pairing at phase `b + 2π r c` under the sector gauge. -/
theorem shiftedAxialGauge_horizontal_pairing (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c : Fin 2 → ℝ) (r : ℤ) (v u : FormVector (linkedPhase b c 0)) :
    weakForm (stationaryField (fun _ => 0) G 0) (shiftedAxialGauge b c r v) (shiftedAxialGauge b c r u) =
      weakForm (stationaryField (fun _ => 0) G c) (axialFormProjection r v) (axialFormProjection r u) := by
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (shiftedAxialGauge_grad_ae b c r v),
    ae_all_iff.mpr (shiftedAxialGauge_grad_ae b c r u)] with x hv hu
  simp only [horizontalPairing,Pi.zero_apply,Complex.ofReal_zero,zero_mul,add_zero,hv,hu,inner_charMul_point]

/-- Multiplication by one torus character preserves the physical pairing. -/
theorem axialGauge_charMul_inner (J : Index) (f g : CellL2) :
    inner ℂ (charMul J f) (charMul J g) = inner ℂ f g := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [charMul_ae J f,charMul_ae J g] with x hf hg
  rw [hf,hg,inner_charMul_point]

/-- The horizontal energy in sector `r` is exactly the transverse energy
at phase `b + 2π r c` after removing the axial character. -/
theorem shiftedAxialGauge_horizontal (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c : Fin 2 → ℝ) (r : ℤ) (u : FormVector (linkedPhase b c 0)) :
    weakForm (stationaryField (fun _ => 0) G 0) (shiftedAxialGauge b c r u) (shiftedAxialGauge b c r u) =
      weakForm (stationaryField (fun _ => 0) G c) (axialFormProjection r u) (axialFormProjection r u) :=
  shiftedAxialGauge_horizontal_pairing G b c r u u

/-- Vanishing of the axial average is precisely vanishing of the
zero-label L² projection. -/
theorem axialL2Projection_zero_of_passiveMean_zero (f : CellL2)
    (hf : passiveMeanL2 {0} f = 0) : axialL2Projection 0 f = 0 := by
  apply sectorL2_ext
  intro n
  rw [axialL2Projection_coeff]
  simpa only [hf,passiveMeanMode_axial_iff] using (passiveMeanL2_coeff {0} f n).symm

private theorem sector_gradient_zero_of_value_zero {k : Phase} (u : FormVector k)
    (hu : u.val = 0) (j : Fin 3) : u.grad j = 0 := by
  apply sectorL2_ext
  intro n
  rw [u.grad_coeff,hu,← coefficientCLM_apply n (0 : CellL2),map_zero,mul_zero]

/-- The horizontal form, an invariant potential, and a constant axial
kinetic term take the sum of the shifted transverse energies. A lower
bound common to the nonzero labels therefore holds on the complement. -/
theorem stationaryHorizontalForm_comparison_lower
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (V : Cell → ℝ) (hV : BoundedPotential V) (hVax : AxiallyInvariant (fun x _ _ => V x))
    (γ θ R : ℝ) (u : FormVector (linkedPhase b c 0)) (hmean : passiveMeanL2 {0} u.val = 0)
    (hsector : ∀ (r : ℤ), r ≠ 0 → ∀ (v : FormVector (linkedPhase (shiftedTransversePhase b c r) 0 0)),
      (∀ n : Index, n 0 ≠ 0 → mFourierCoeff v.val n = 0) →
      R*‖v.val‖^2 ≤ (weakForm (stationaryField (fun _ => 0) G 0) v v).re +
        γ*(inner ℂ v.val (potentialOperator V hV v.val)).re +
        θ*((2*Real.pi*r)^2*‖v.val‖^2)) :
    R*‖u.val‖^2 ≤ (weakForm (stationaryField (fun _ => 0) G c) u u).re +
      γ*(inner ℂ u.val (potentialOperator V hV u.val)).re + θ*‖u.grad 0‖^2 := by
  let A := stationaryField (fun _ => 0) G c
  let hA := continuous_boundedField (stationaryField_continuous (fun _ => 0) G c continuous_const hG)
  let W := potentialOperator V hV
  let uR := fun r : ℤ => axialFormProjection r u
  have hform := RCLike.hasSum_re ℂ (stationaryHorizontalForm_axial_hasSum G c hG u u)
  change HasSum (fun r => (weakForm A (uR r) (uR r)).re) (weakForm A u u).re at hform
  have hpot := (RCLike.hasSum_re ℂ (transversePotential_axial_hasSum V hV hVax u.val u.val)).mul_left γ
  change HasSum (fun r : ℤ => γ*(inner ℂ (axialL2Projection r u.val) (W (axialL2Projection r u.val))).re)
    (γ*(inner ℂ u.val (W u.val)).re) at hpot
  have hgrad := (axialL2Projection_norm_hasSum (u.grad 0)).mul_left θ
  let S := fun r : ℤ => (weakForm A (uR r) (uR r)).re +
    γ * (inner ℂ (uR r).val (W (uR r).val)).re + θ*‖(uR r).grad 0‖^2
  have hs : HasSum S ((weakForm A u u).re + γ*(inner ℂ u.val (W u.val)).re + θ*‖u.grad 0‖^2) := by
    simpa only [S,uR,axialFormProjection_value,axialFormProjection_gradient,A,W] using
      (hform.add hpot).add hgrad
  have hmass : HasSum (fun r : ℤ => R*‖(uR r).val‖^2) (R*‖u.val‖^2) := by
    simpa only [uR,axialFormProjection_value] using (axialL2Projection_norm_hasSum u.val).mul_left R
  rw [← hmass.tsum_eq,← hs.tsum_eq]
  apply hmass.summable.tsum_le_tsum _ hs.summable
  intro r
  by_cases h0 : r = 0
  · subst r
    have hz : (uR 0).val = 0 := axialL2Projection_zero_of_passiveMean_zero u.val hmean
    have hgz := sector_gradient_zero_of_value_zero (uR 0) hz
    simp [S,hz,weakForm_eq_fieldEntryCLM A hA,hgz]
  · let v := shiftedAxialGauge b c r u
    have hm : ‖v.val‖^2 = ‖(uR r).val‖^2 := shiftedAxialGauge_mass b c r u
    have hp : (inner ℂ v.val (W v.val)).re = (inner ℂ (uR r).val (W (uR r).val)).re :=
      shiftedAxialGauge_potential b c r u V hV
    have hf : weakForm (stationaryField (fun _ => 0) G 0) v v = weakForm A (uR r) (uR r) :=
      shiftedAxialGauge_horizontal G b c r u
    have hg : ‖(uR r).grad 0‖^2 = (2*Real.pi*r)^2*‖(uR r).val‖^2 := by
      have he : (uR r).grad 0 = ((2*Real.pi*r : ℝ) : ℂ) • (uR r).val := by
        simpa only [linkedPhase_zero_coordinate,add_zero] using axialFormProjection_first_gradient r u
      rw [he,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    change _ ≤ (weakForm A (uR r) (uR r)).re + γ*(inner ℂ (uR r).val (W (uR r).val)).re +
      θ*‖(uR r).grad 0‖^2
    rw [hg,← hm,← hp,← hf]
    exact hsector r h0 v (shiftedAxialGauge_coeff_eq_zero b c r u)

/-- The true axial slice floor is a bounded transverse multiplication
coefficient and can be used in the shifted-label comparison. -/
theorem stationaryField_shiftedSector_lower (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    {a δ R : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (u : FormVector (linkedPhase b c 0)) (hmean : passiveMeanL2 {0} u.val = 0)
    (hsector : ∀ (r : ℤ), r ≠ 0 → ∀ (v : FormVector (linkedPhase (shiftedTransversePhase b c r) 0 0)),
      (∀ n : Index, n 0 ≠ 0 → mFourierCoeff v.val n = 0) →
      R*‖v.val‖^2 ≤ (weakForm (stationaryField (fun _ => 0) G 0) v v).re +
        (1-δ)*(inner ℂ v.val (axialThresholdMultiplier hα (fun x => ha.trans (hαa x)) v.val)).re +
        (δ*a)*((2*Real.pi*r)^2*‖v.val‖^2)) :
    R*‖u.val‖^2 ≤ (weakForm (stationaryField α G c) u u).re := by
  let V := passiveSliceLift {0} (axialSliceThreshold α)
  have hV : BoundedPotential V := by
    have hC (i j : Fin 3) : Continuous (fun x => axialSliceField α x i j) := by
      by_cases h : i=0 ∧ j=0 <;> simp [axialSliceField,h,hα,continuous_const]
    have hC₀ (x : Cell) (z : Fin 3 → ℂ) : 0 ≤ (pairing (axialSliceField α) x z z).re := by
      have he : pairing (axialSliceField α) x z z = (α x : ℂ)*inner ℂ (z 0) (z 0) := by
        simp only [pairing,axialSliceField,Fin.sum_univ_three,show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide,eq_self,true_and,false_and,and_false,
          ite_true,ite_false,Complex.ofReal_zero,zero_mul,add_zero]
      rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      change 0 ≤ α x*RCLike.re (inner ℂ (z 0) (z 0))
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact mul_nonneg (ha.trans (hαa x)) (sq_nonneg _)
    exact passiveRayleighFloor_boundedPotential (by simp) hC hC₀
  have hVax : AxiallyInvariant (fun x _ _ => V x) := by
    apply axiallyInvariant_of_independent
    intro x y h
    have hx : (passiveSliceChart {0} x).2 = (passiveSliceChart {0} y).2 := by
      funext j
      exact h j (fun he => j.property (Finset.mem_singleton.mpr he))
    simp [V,passiveSliceLift,hx]
  have hlow := stationaryHorizontalForm_comparison_lower G b c hG V hV hVax (1-δ) (δ*a) R u hmean hsector
  have hblend := stationaryField_axialBlend_lower α G b c hα hG ha hαa hδ hδ₁ u hmean
  apply hlow.trans
  change _ + (1-δ)*(inner ℂ u.val (axialThresholdMultiplier hα (fun x => ha.trans (hαa x)) u.val)).re +
    δ*a*‖u.grad 0‖^2 ≤ _
  linarith only [hblend]

private theorem zeroAxialPhase (b c : Fin 2 → ℝ) :
    ∀ i ∈ ({0} : Finset (Fin 3)), linkedPhase b c 0 i = 0 := by
  intro i hi
  obtain rfl := Finset.mem_singleton.mp hi
  rfl

private theorem zeroAxialPhase_slope_irrelevant (b c : Fin 2 → ℝ) :
    linkedPhase b c 0 = linkedPhase b 0 0 := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rfl
  · simp [linkedPhase]

/-- A strict common lower bound on the nonzero axial sectors reduces
spectral presence to the unshifted transverse block. -/
theorem stationaryField_present_iff_transverse_of_shiftedSector_lower (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    {a δ R E : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hER : E < R)
    (hsector : ∀ (r : ℤ), r ≠ 0 → ∀ (v : FormVector (linkedPhase (shiftedTransversePhase b c r) 0 0)),
      (∀ n : Index, n 0 ≠ 0 → mFourierCoeff v.val n = 0) →
      R*‖v.val‖^2 ≤ (weakForm (stationaryField (fun _ => 0) G 0) v v).re +
        (1-δ)*(inner ℂ v.val (axialThresholdMultiplier hα (fun x => ha.trans (hαa x)) v.val)).re +
        (δ*a)*((2*Real.pi*r)^2*‖v.val‖^2)) :
    Present (stationaryField α G c) (linkedPhase b c 0) E ↔ TransversePresent G b E := by
  let A := stationaryField α G c
  let k := linkedPhase b c 0
  have hA := continuous_boundedField (stationaryField_continuous α G c hα hG)
  have hz (u : formGraph 0) (hu : passiveMeanGraph {0} 0 u = 0) (hne : u ≠ 0) :
      0 < (weakForm A (fibreChart k u) (fibreChart k u) +
        inner ℂ (formGraphValue 0 u) ((0 : CellL2 →L[ℂ] CellL2) (formGraphValue 0 u)) -
        (E : ℂ)*inner ℂ (formGraphValue 0 u) ((1 : CellL2 →L[ℂ] CellL2) (formGraphValue 0 u))).re := by
    let w := fibreChart k u
    let f := formGraphValue 0 u
    have hf : f ≠ 0 := fun h => hne (formGraph_zero_of_value_zero 0 u h)
    have hm : passiveMeanL2 {0} w.val = 0 := by
      rw [chart_value]
      exact (passiveMeanGraph_eq_zero_iff_value_eq_zero {0} 0 u).mp hu
    have h := stationaryField_shiftedSector_lower α G b c hα hG ha hαa hδ hδ₁ w hm hsector
    rw [chart_value] at h
    have hlt := (mul_lt_mul_of_pos_right hER (sq_pos_of_pos (norm_pos_iff.mpr hf))).trans_le h
    have he : (inner ℂ f f).re = ‖f‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
    change 0 < (weakForm A w w + inner ℂ f ((0 : CellL2 →L[ℂ] CellL2) f) -
      (E : ℂ)*inner ℂ f ((1 : CellL2 →L[ℂ] CellL2) f)).re
    simpa only [zero_apply,inner_zero_right,add_zero,one_apply_eq_self,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,he] using sub_pos.mpr hlt
  have hred := (stationaryField_passiveFourierSolenoidal α G c).presentWithPotentialAndMass_iff_passiveMean hA
    (stationaryField_symmetric α G c hGsym) (zeroAxialPhase b c) 0 1 E (by simp) (by simp) hz
  have hord : Present A k E ↔ PresentWithPotentialAndMass A 0 1 k E := by
    simp [Present,PresentWithPotentialAndMass]
  apply hord.trans (hred.trans ?_)
  unfold TransversePresent
  constructor <;> rintro ⟨u,hu,hu₀,htest⟩ <;> refine ⟨u,hu,hu₀,fun v hv => ?_⟩
  · have h := htest v hv
    rw [stationaryField_weakForm_axialZero_eq_transverse α G b c hv hu₀,zeroAxialPhase_slope_irrelevant b c] at h
    exact h
  · rw [stationaryField_weakForm_axialZero_eq_transverse α G b c hv hu₀,zeroAxialPhase_slope_irrelevant b c]
    exact htest v hv

/-- Rayleigh quotients for the transverse form with a fraction of the
axial slice energy as a multiplication potential. This uses the full
Sobolev domain on axial label zero. -/
def transverseRayleighValues (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x) (δ : ℝ) (b : Fin 2 → ℝ) : Set ℝ :=
  {e | ∃ u : FormVector (linkedPhase b 0 0), u.val ≠ 0 ∧
    (∀ n : Index, n 0 ≠ 0 → mFourierCoeff u.val n = 0) ∧
    e = ((weakForm (stationaryField (fun _ => 0) G 0) u u).re +
      (1-δ)*(inner ℂ u.val (axialThresholdMultiplier hα hα₀ u.val)).re)/‖u.val‖^2}

def transverseRayleighBottom (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x) (δ : ℝ) (b : Fin 2 → ℝ) : ℝ :=
  sInf (transverseRayleighValues α G hα hα₀ δ b)

private theorem transverseRayleighValues_nonempty (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (δ : ℝ) (b : Fin 2 → ℝ) : (transverseRayleighValues α G hα hα₀ δ b).Nonempty := by
  refine ⟨_, modeVector (linkedPhase b 0 0) 0, mFourierBasis.orthonormal.ne_zero 0, ?_, rfl⟩
  intro n hn
  have hn' : n ≠ 0 := fun he => hn (by rw [he]; rfl)
  change mFourierCoeff (mFourierBasis (d := Fin 3) (0 : Index)) n = 0
  rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_eq_of_ne hn']

private theorem axialThresholdMultiplier_nonneg {α : Cell → ℝ} (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (f : CellL2) : 0 ≤ (inner ℂ f (axialThresholdMultiplier hα hα₀ f)).re := by
  unfold axialThresholdMultiplier axialSliceThreshold
  rw [(potentialOperator_re_eq_weighted_integral _ _ f).2]
  apply integral_nonneg
  intro x
  have hh := axialSliceThreshold_ge hα (a := 0) le_rfl hα₀ ((passiveSliceChart {0} x).2)
  rw [zero_mul] at hh
  exact mul_nonneg hh (sq_nonneg _)

private theorem transverseRayleighValues_nonnegative (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (hG : ∀ i j, Continuous fun y => G y i j) (hG₀ : RealElliptic (stationaryField (fun _ => 0) G 0) 0)
    {δ : ℝ} (hδ₁ : δ ≤ 1) (b : Fin 2 → ℝ) :
    ∀ e ∈ transverseRayleighValues α G hα hα₀ δ b, 0 ≤ e := by
  rintro _ ⟨u,_,_,rfl⟩
  have hweak : 0 ≤ (weakForm (stationaryField (fun _ => 0) G 0) u u).re := by
    simpa only [zero_mul] using weakForm_floor
      (continuous_boundedField (stationaryField_continuous (fun _ => 0) G 0 continuous_const hG)) hG₀ u
  exact div_nonneg (add_nonneg hweak (mul_nonneg (sub_nonneg.mpr hδ₁)
    (axialThresholdMultiplier_nonneg hα hα₀ u.val))) (sq_nonneg _)

theorem transverseRayleighBottom_nonneg (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (hG : ∀ i j, Continuous fun y => G y i j) (hG₀ : RealElliptic (stationaryField (fun _ => 0) G 0) 0)
    {δ : ℝ} (hδ₁ : δ ≤ 1) (b : Fin 2 → ℝ) :
    0 ≤ transverseRayleighBottom α G hα hα₀ δ b :=
  le_csInf (transverseRayleighValues_nonempty α G hα hα₀ δ b)
    (transverseRayleighValues_nonnegative α G hα hα₀ hG hG₀ hδ₁ b)

/-- The variational bound used in Class 43. The infimum is over all nonzero
axial labels, and each transverse Rayleigh problem uses its own shifted phase. -/
def shiftedSectorBottom (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x) (a δ : ℝ) (b c : Fin 2 → ℝ) : ℝ :=
  sInf (Set.range fun r : {r : ℤ // r ≠ 0} =>
    transverseRayleighBottom α G hα hα₀ δ (shiftedTransversePhase b c r) + δ*a*(2*Real.pi*(r : ℤ))^2)

/-- The variational condition at one phase excludes contribution from all
nonzero axial labels. Omitting the same energy from the zero-label block
there is enough to exclude a flat band. -/
theorem stationaryField_present_iff_transverse_below_shiftedSectorBottom (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i) (hG₀ : RealElliptic (stationaryField (fun _ => 0) G 0) 0)
    {a δ E : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hE : E < shiftedSectorBottom α G hα (fun x => ha.trans (hαa x)) a δ b c) :
    Present (stationaryField α G c) (linkedPhase b c 0) E ↔ TransversePresent G b E := by
  let hα₀ (x : Cell) : 0 ≤ α x := ha.trans (hαa x)
  let R := shiftedSectorBottom α G hα hα₀ a δ b c
  have hR (r : ℤ) (hr : r ≠ 0) :
      R ≤ transverseRayleighBottom α G hα hα₀ δ (shiftedTransversePhase b c r) +
        δ*a*(2*Real.pi*r)^2 := by
    unfold R shiftedSectorBottom
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨j,rfl⟩
      exact add_nonneg (transverseRayleighBottom_nonneg α G hα hα₀ hG hG₀ hδ₁ _)
        (mul_nonneg (mul_nonneg hδ ha) (sq_nonneg _))
    · exact Set.mem_range_self (⟨r,hr⟩ : {j : ℤ // j ≠ 0})
  apply stationaryField_present_iff_transverse_of_shiftedSector_lower α G b c hα hG hGsym ha hαa hδ hδ₁ hE
  intro r hr v hv
  let q := shiftedTransversePhase b c r
  let T := (weakForm (stationaryField (fun _ => 0) G 0) v v).re +
    (1-δ)*(inner ℂ v.val (axialThresholdMultiplier hα hα₀ v.val)).re
  have hq : transverseRayleighBottom α G hα hα₀ δ q * ‖v.val‖^2 ≤ T := by
    by_cases hv₀ : v.val = 0
    · have hgrad := sector_gradient_zero_of_value_zero v hv₀
      simp [T,hv₀,weakForm_eq_fieldEntryCLM _ (continuous_boundedField
        (stationaryField_continuous (fun _ => 0) G 0 continuous_const hG)),hgrad]
    · apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv₀))).mp
      apply csInf_le
      · exact ⟨0, transverseRayleighValues_nonnegative α G hα hα₀ hG hG₀ hδ₁ q⟩
      · exact ⟨v,hv₀,hv,rfl⟩
  calc
    R*‖v.val‖^2 ≤ (transverseRayleighBottom α G hα hα₀ δ q + δ*a*(2*Real.pi*r)^2)*‖v.val‖^2 :=
      mul_le_mul_of_nonneg_right (hR r hr) (sq_nonneg _)
    _ = transverseRayleighBottom α G hα hα₀ δ q*‖v.val‖^2 +
        (δ*a)*((2*Real.pi*r)^2*‖v.val‖^2) := by ring
    _ ≤ T+(δ*a)*((2*Real.pi*r)^2*‖v.val‖^2) := add_le_add hq le_rfl

/-- Infimum of the phase-translated transverse bounds with a quadratic
penalty on the nonzero axial labels. -/
def shiftedPhaseInfimum (q : (Fin 2 → ℝ) → ℝ) (θ : ℝ) (b c : Fin 2 → ℝ) : ℝ :=
  sInf (Set.range fun r : {r : ℤ // r ≠ 0} =>
    q (shiftedTransversePhase b c r) + θ*(2*Real.pi*(r : ℤ))^2)

private theorem shiftedPhaseInfimum_lower_range (q : (Fin 2 → ℝ) → ℝ) (hq : ∀ b, 0 ≤ q b)
    {θ : ℝ} (hθ : 0 ≤ θ) (b c : Fin 2 → ℝ) (r : ℤ) (hr : r ≠ 0) :
    shiftedPhaseInfimum q θ b c ≤ q (shiftedTransversePhase b c r) + θ*(2*Real.pi*r)^2 := by
  unfold shiftedPhaseInfimum
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact add_nonneg (hq _) (mul_nonneg hθ (sq_nonneg _))
  · exact Set.mem_range_self (⟨r,hr⟩ : {j : ℤ // j ≠ 0})

private theorem shiftedPhaseInfimum_le_of_all (q : (Fin 2 → ℝ) → ℝ) (θ : ℝ) (b c : Fin 2 → ℝ)
    (L : ℝ) (hL : ∀ r : ℤ, r ≠ 0 → L ≤ q (shiftedTransversePhase b c r) + θ*(2*Real.pi*r)^2) :
    L ≤ shiftedPhaseInfimum q θ b c := by
  apply le_csInf
  · exact ⟨_,Set.mem_range_self (⟨1,one_ne_zero⟩ : {j : ℤ // j ≠ 0})⟩
  · rintro _ ⟨j,rfl⟩
    exact hL j j.property

private theorem shiftedTransversePhase_dist (b b' c : Fin 2 → ℝ) (r : ℤ) :
    dist (shiftedTransversePhase b c r) (shiftedTransversePhase b' c r) = dist b b' := by
  rw [dist_eq_norm,dist_eq_norm]
  congr 1
  funext j
  change b j+c j*(2*Real.pi*r) - (b' j+c j*(2*Real.pi*r)) = b j-b' j
  ring

/-- A uniform modulus for the transverse bottom works simultaneously for
every shifted label, including when the axial kinetic penalty is zero. -/
theorem shiftedPhaseInfimum_isOpen_uniform (q : (Fin 2 → ℝ) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hc : UniformContinuous q) {θ : ℝ} (hθ : 0 ≤ θ) (c : Fin 2 → ℝ) (E : ℝ) :
    IsOpen {b | E < shiftedPhaseInfimum q θ b c} := by
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  let R := shiftedPhaseInfimum q θ b c
  let L := (E+R)/2
  have hm : E < L ∧ L < R := by
    change E < R at hb
    dsimp [L]
    constructor <;> linarith
  obtain ⟨s,hs,hmq⟩ :=
    (Metric.uniformContinuous_iff.mp hc) (R-L) (sub_pos.mpr hm.2)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨s,hs,fun b' hb' => hm.1.trans_le ?_⟩
  apply shiftedPhaseInfimum_le_of_all
  intro r hr
  have ht := shiftedPhaseInfimum_lower_range q hq hθ b c r hr
  have hd := hmq (show dist (shiftedTransversePhase b c r) (shiftedTransversePhase b' c r) < s by
    rwa [shiftedTransversePhase_dist,dist_comm])
  rw [Real.dist_eq] at hd
  change R ≤ _ at ht
  linarith only [ht,(abs_lt.mp hd).2]

private theorem shiftedPhaseInfimum_tail (q : (Fin 2 → ℝ) → ℝ) (hq : ∀ b, 0 ≤ q b)
    {θ : ℝ} (hθ : 0 < θ) (c : Fin 2 → ℝ) (L : ℝ) :
    ∃ K : ℤ, ∀ b (r : ℤ), r ∉ Set.Icc (-K) K →
      L ≤ q (shiftedTransversePhase b c r) + θ*(2*Real.pi*r)^2 := by
  let h := θ*(2*Real.pi)^2
  have hh : 0 < h := by dsimp [h]; positivity
  obtain ⟨K,hK⟩ := exists_int_gt (max 1 (L/h))
  refine ⟨K, ?_⟩
  intro b r hr
  have hKpos : (0 : ℤ) ≤ K := by
    have h := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) (L/h))) hK
    exact_mod_cast h.le
  have hKr : K ≤ |r| := by
    have hn : ¬ (-K ≤ r ∧ r ≤ K) := hr
    by_cases hneg : 0 ≤ r
    · rw [abs_of_nonneg hneg]
      by_contra! hlt
      exact hn ⟨by omega,hlt.le⟩
    · rw [abs_of_nonpos (le_of_not_ge hneg)]
      by_contra! hlt
      exact hn ⟨by omega,by omega⟩
  have hKr' : (K : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast hKr
  have h1 : 1 ≤ |(r : ℝ)| := (le_max_left _ _).trans (hK.le.trans hKr')
  have hn : |(r : ℝ)| ≤ (r : ℝ)^2 := by
    rw [← sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg (r : ℝ))]
  have hL : L ≤ h*(r : ℝ)^2 := by
    have H : L/h ≤ (r : ℝ)^2 := (le_max_right _ _).trans (hK.le.trans (hKr'.trans hn))
    exact ((div_le_iff₀ hh).mp H).trans_eq (mul_comm _ _)
  have he : h*(r : ℝ)^2 = θ*(2*Real.pi*r)^2 := by dsimp [h]; ring
  exact (hL.trans_eq he).trans (le_add_of_nonneg_left (hq _))

/-- With a positive axial penalty only finitely many labels can affect a
strict bound near the given energy, so ordinary continuity is sufficient. -/
theorem shiftedPhaseInfimum_isOpen_positive_penalty (q : (Fin 2 → ℝ) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (hc : Continuous q) {θ : ℝ} (hθ : 0 < θ) (c : Fin 2 → ℝ) (E : ℝ) :
    IsOpen {b | E < shiftedPhaseInfimum q θ b c} := by
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  let R := shiftedPhaseInfimum q θ b c
  let L := (E+R)/2
  have hm : E < L ∧ L < R := by
    change E < R at hb
    dsimp [L]
    constructor <;> linarith
  obtain ⟨K,hK⟩ := shiftedPhaseInfimum_tail q hq hθ c L
  let S := Set.Icc (-K) K
  have hfinite : S.Finite := Set.finite_Icc _ _
  have H : ∀ᶠ b' in 𝓝 b, ∀ r ∈ S, r ≠ 0 →
      L ≤ q (shiftedTransversePhase b' c r) + θ*(2*Real.pi*r)^2 := by
    apply (Filter.eventually_all_finite hfinite).mpr
    intro r _
    by_cases hr : r = 0
    · simp [hr]
    · have hcr : Continuous (fun b' => shiftedTransversePhase b' c r) := by
        exact continuous_pi fun j => (continuous_apply j).add continuous_const
      have hcont : Continuous (fun b' => q (shiftedTransversePhase b' c r)+θ*(2*Real.pi*r)^2) :=
        (hc.comp hcr).add continuous_const
      have hl : L < q (shiftedTransversePhase b c r)+θ*(2*Real.pi*r)^2 :=
        hm.2.trans_le (shiftedPhaseInfimum_lower_range q hq hθ.le b c r hr)
      have hj : {b' | L < q (shiftedTransversePhase b' c r)+θ*(2*Real.pi*r)^2} ∈ 𝓝 b :=
        (isOpen_lt continuous_const hcont).mem_nhds hl
      filter_upwards [hj] with b' hb'
      exact fun _ => hb'.le
  filter_upwards [H] with b' hb'
  apply hm.1.trans_le
  apply shiftedPhaseInfimum_le_of_all
  intro r hr
  by_cases hrS : r ∈ S
  · exact hb' r hrS hr
  · exact hK b' r hrS

/-- A strict bound at one phase gives an open set for the transverse
omission argument. The omission property is an explicit hypothesis,
as is the continuity of the transverse variational bottom. -/
theorem stationaryField_not_flat_of_shiftedSectorBottom (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i) (hG₀ : RealElliptic (stationaryField (fun _ => 0) G 0) 0)
    {a δ E : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hcont : UniformContinuous (transverseRayleighBottom α G hα (fun x => ha.trans (hαa x)) δ) ∨
      (0 < δ*a ∧ Continuous (transverseRayleighBottom α G hα (fun x => ha.trans (hαa x)) δ)))
    (homit : ∀ U : Set (Fin 2 → ℝ), IsOpen U → U.Nonempty → ∃ p ∈ U, ¬ TransversePresent G p E)
    (hE : E < shiftedSectorBottom α G hα (fun x => ha.trans (hαa x)) a δ b c) :
    ¬ Flat (stationaryField α G c) E := by
  let q := transverseRayleighBottom α G hα (fun x => ha.trans (hαa x)) δ
  let U := {p | E < shiftedPhaseInfimum q (δ*a) p c}
  have hq := transverseRayleighBottom_nonneg α G hα (fun x => ha.trans (hαa x)) hG hG₀ hδ₁
  have ho : IsOpen U := by
    rcases hcont with huc | ⟨hp,hc⟩
    · exact shiftedPhaseInfimum_isOpen_uniform q hq huc (mul_nonneg hδ ha) c E
    · exact shiftedPhaseInfimum_isOpen_positive_penalty q hq hc hp c E
  have hu : U.Nonempty := ⟨b,hE⟩
  obtain ⟨p,hp,hnp⟩ := homit U ho hu
  have heq := stationaryField_present_iff_transverse_below_shiftedSectorBottom α G p c
    hα hG hGsym hG₀ ha hαa hδ hδ₁ hp
  exact fun hflat => hnp (heq.mp (hflat (linkedPhase p c 0)))

/-- In the zero-slope geometry and with no kinetic penalty, every
translated variational problem is the same transverse problem. -/
theorem shiftedSectorBottom_zeroSlope_zeroPenalty (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (a : ℝ) (b : Fin 2 → ℝ) :
    shiftedSectorBottom α G hα hα₀ a 0 b 0 = transverseRayleighBottom α G hα hα₀ 0 b := by
  have hshift (r : ℤ) : shiftedTransversePhase b 0 r = b := by
    funext j
    simp [shiftedTransversePhase]
  unfold shiftedSectorBottom
  have hrange : Set.range (fun r : {r : ℤ // r ≠ 0} =>
      transverseRayleighBottom α G hα hα₀ 0 (shiftedTransversePhase b 0 r) +
        0*a*(2*Real.pi*(r : ℤ))^2) = {transverseRayleighBottom α G hα hα₀ 0 b} := by
    simp only [hshift,zero_mul,add_zero]
    ext y
    constructor
    · rintro ⟨r,rfl⟩
      rfl
    · intro hy
      exact ⟨⟨1,one_ne_zero⟩,(Set.mem_singleton_iff.mp hy).symm⟩
  rw [hrange,csInf_singleton]

/-- Zero slope allows the full axial slice multiplication term. A strict
bound at any transverse phase then suffices, given transverse omission
on open sets and continuity of the variational bottom. -/
theorem stationaryField_not_flat_zeroSlope_of_transverseBottom (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i) (hG₀ : RealElliptic (stationaryField (fun _ => 0) G 0) 0)
    {a E : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x)
    (hcont : Continuous (transverseRayleighBottom α G hα (fun x => ha.trans (hαa x)) 0))
    (homit : ∀ U : Set (Fin 2 → ℝ), IsOpen U → U.Nonempty → ∃ p ∈ U, ¬ TransversePresent G p E)
    (hE : E < transverseRayleighBottom α G hα (fun x => ha.trans (hαa x)) 0 b) :
    ¬ Flat (stationaryField α G 0) E := by
  let U := {p | E < transverseRayleighBottom α G hα (fun x => ha.trans (hαa x)) 0 p}
  obtain ⟨p,hp,hnp⟩ := homit U (isOpen_lt continuous_const hcont) ⟨b,hE⟩
  have hp' : E < shiftedSectorBottom α G hα (fun x => ha.trans (hαa x)) a 0 p 0 := by
    rw [shiftedSectorBottom_zeroSlope_zeroPenalty]
    exact hp
  have heq := stationaryField_present_iff_transverse_below_shiftedSectorBottom α G p 0
    hα hG hGsym hG₀ ha hαa le_rfl zero_le_one hp'
  exact fun hflat => hnp (heq.mp (hflat (linkedPhase p 0 0)))

end Class43
end PeriodicAcoustic
