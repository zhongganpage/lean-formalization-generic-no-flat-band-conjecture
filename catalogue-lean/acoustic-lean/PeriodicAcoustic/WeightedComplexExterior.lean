import PeriodicAcoustic.FiniteFibreEnergies
import PeriodicAcoustic.SharpComplexExterior

/-! Positive diagonal Fourier weights give an equivalent Hilbert norm on
the exterior graph. A diagonal chart realizes the new norm using the
existing graph Hilbert space, with no change of the exterior modes. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The Fourier multiplier in the square of the periodic form graph norm. -/
def referenceFourierWeight (n : Index) : ℝ := 1 + modeWeight 0 n

theorem referenceFourierWeight_pos (n : Index) : 0 < referenceFourierWeight n := by
  unfold referenceFourierWeight
  linarith [modeWeight_nonneg 0 n]

private def graphFourierCoeff (n : Index) : formGraph 0 →L[ℂ] ℂ :=
  (coefficientCLM n).comp (formGraphValue 0)

@[simp] private theorem graphFourierCoeff_apply (n : Index) (u : formGraph 0) :
    graphFourierCoeff n u = mFourierCoeff (formGraphValue 0 u) n :=
  coefficientCLM_apply n _

private theorem graphFourierCoeff_equiv (n : Index) (u : formGraph 0) :
    graphFourierCoeff n u = mFourierCoeff (formGraphEquiv 0 u).val n :=
  coefficientCLM_apply n _

private theorem graph_eq_of_coeff_eq {u v : formGraph 0}
    (h : ∀ n, graphFourierCoeff n u = graphFourierCoeff n v) : u = v := by
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub, sub_eq_zero]
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr, graphFourierCoeff_apply] using h n

private theorem referenceFourier_summable (u : formGraph 0) :
    Summable fun n => referenceFourierWeight n * ‖graphFourierCoeff n u‖ ^ 2 := by
  let v := formGraphEquiv 0 u
  have hk := (gradient_parseval 0 v.val v.grad v.grad_coeff).summable
  have hm := (hasSum_sq_mFourierCoeff (formGraphValue 0 u)).summable
  change Summable (fun n => modeWeight 0 n * ‖mFourierCoeff (formGraphValue 0 u) n‖ ^ 2) at hk
  simpa only [referenceFourierWeight, graphFourierCoeff_apply, add_mul, one_mul] using hm.add hk

private theorem norm_sq_eq_full_fourier_weight (u : formGraph 0) :
    ‖u‖ ^ 2 = ∑' n, referenceFourierWeight n * ‖graphFourierCoeff n u‖ ^ 2 := by
  let v := formGraphEquiv 0 u
  have hk := (gradient_parseval 0 v.val v.grad v.grad_coeff).summable
  have hm := (hasSum_sq_mFourierCoeff (formGraphValue 0 u)).summable
  change Summable (fun n => modeWeight 0 n * ‖mFourierCoeff (formGraphValue 0 u) n‖ ^ 2) at hk
  simp only [referenceFourierWeight, graphFourierCoeff_apply, add_mul, one_mul]
  rw [Summable.tsum_add hm hk, formGraph_kinetic_norm, ← mass_eq_norm]
  rfl

private theorem graphFourierCoeff_zero_of_mem (S : Finset Index) (u : exteriorGraph 0 S)
    (n : Index) (hn : n ∈ S) : graphFourierCoeff n u.1 = 0 := by
  rw [graphFourierCoeff_apply]
  exact (mem_exteriorGraph 0 S u.1).mp u.property n hn

/-- The graph norm in Fourier coordinates, with only exterior labels. -/
theorem exteriorGraph_norm_sq_eq_fourier_weight (S : Finset Index) (u : exteriorGraph 0 S) :
    ‖u‖ ^ 2 = ∑' n : {n : Index // n ∉ S},
      referenceFourierWeight n.1 * ‖mFourierCoeff (formGraphValue 0 u.1) n.1‖ ^ 2 := by
  simp_rw [← graphFourierCoeff_apply]
  change ‖u.1‖ ^ 2 = _
  rw [norm_sq_eq_full_fourier_weight]
  let f (n : Index) := referenceFourierWeight n * ‖graphFourierCoeff n u.1‖ ^ 2
  change (∑' n, f n) = ∑' n : {n : Index // n ∉ S}, f n.1
  symm
  calc
    _ = ∑' n, Set.indicator {n : Index | n ∉ S} f n := tsum_subtype {n : Index | n ∉ S} f
    _ = _ := tsum_congr fun n => by
      by_cases hn : n ∈ S
      · have hz : mFourierCoeff (formGraphValue 0 u.1) n = 0 := by
          simpa only [graphFourierCoeff_apply] using graphFourierCoeff_zero_of_mem S u n hn
        simp [f, hn, hz]
      · simp [hn]

private theorem exists_graph_fourier_multiplier (q : Index → ℂ) (M : ℝ)
    (hq : ∀ n, ‖q n‖ ≤ M) (u : formGraph 0) :
    ∃ v : formGraph 0, ∀ n, graphFourierCoeff n v = q n * graphFourierCoeff n u := by
  let v := formGraphEquiv 0 u
  let c := mFourierCoeff (formGraphValue 0 u)
  have hm := (hasSum_sq_mFourierCoeff (formGraphValue 0 u)).summable
  have hk := (gradient_parseval 0 v.val v.grad v.grad_coeff).summable
  change Summable (fun n => modeWeight 0 n * ‖c n‖ ^ 2) at hk
  have hsq (n) : ‖q n * c n‖ ^ 2 ≤ M ^ 2 * ‖c n‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hq n) 2) (sq_nonneg _)
  have hmass := Summable.of_nonneg_of_le (fun n => sq_nonneg ‖q n * c n‖) hsq (hm.mul_left (M ^ 2))
  have hkin : Summable (fun n => modeWeight 0 n * ‖q n * c n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (modeWeight_nonneg 0 n) (sq_nonneg _))
      (fun n => ?_) (hk.mul_left (M ^ 2))
    calc
      _ ≤ modeWeight 0 n * (M ^ 2 * ‖c n‖ ^ 2) := mul_le_mul_of_nonneg_left (hsq n) (modeWeight_nonneg 0 n)
      _ = _ := by ring
  obtain ⟨w, hw⟩ := (exists_formVector_iff 0 (fun n => q n * c n)).mpr ⟨hmass, hkin⟩
  refine ⟨(formGraphEquiv 0).symm w, fun n => ?_⟩
  rw [graphFourierCoeff_equiv, Equiv.apply_symm_apply, graphFourierCoeff_apply]
  exact hw n

private def graphFourierMultiplierLinear (q : Index → ℂ) (M : ℝ) (hq : ∀ n, ‖q n‖ ≤ M) :
    formGraph 0 →ₗ[ℂ] formGraph 0 := by
  let f (u : formGraph 0) := (exists_graph_fourier_multiplier q M hq u).choose
  have hf (u : formGraph 0) (n : Index) : graphFourierCoeff n (f u) = q n * graphFourierCoeff n u :=
    (exists_graph_fourier_multiplier q M hq u).choose_spec n
  exact {
    toFun := f
    map_add' := fun u v => graph_eq_of_coeff_eq (fun n => by rw [hf, map_add, map_add, hf, hf, mul_add])
    map_smul' := fun z u => graph_eq_of_coeff_eq (fun n => by
      rw [hf, map_smul, map_smul, hf, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
      ring) }

@[simp] private theorem graphFourierMultiplierLinear_coeff (q : Index → ℂ) (M : ℝ)
    (hq : ∀ n, ‖q n‖ ≤ M) (u : formGraph 0) (n : Index) :
    graphFourierCoeff n (graphFourierMultiplierLinear q M hq u) = q n * graphFourierCoeff n u :=
  (exists_graph_fourier_multiplier q M hq u).choose_spec n

private def graphFourierMultiplier (q : Index → ℂ) (M : ℝ) (hM : 0 ≤ M) (hq : ∀ n, ‖q n‖ ≤ M) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  (graphFourierMultiplierLinear q M hq).mkContinuous M fun u => by
    let v := graphFourierMultiplierLinear q M hq u
    change ‖v‖ ≤ M * ‖u‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
    calc
      ‖v‖ ^ 2 = ∑' n, referenceFourierWeight n * ‖graphFourierCoeff n v‖ ^ 2 := norm_sq_eq_full_fourier_weight v
      _ ≤ ∑' n, M ^ 2 * (referenceFourierWeight n * ‖graphFourierCoeff n u‖ ^ 2) := by
        apply (referenceFourier_summable v).tsum_le_tsum _ ((referenceFourier_summable u).mul_left _)
        intro n
        rw [show graphFourierCoeff n v = _ from graphFourierMultiplierLinear_coeff q M hq u n, norm_mul,
          mul_pow, mul_left_comm (M ^ 2)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hq n) 2) (sq_nonneg _))
          (referenceFourierWeight_pos n).le
      _ = (M * ‖u‖) ^ 2 := by rw [tsum_mul_left, ← norm_sq_eq_full_fourier_weight, mul_pow]

/-- A bounded diagonal Fourier multiplier preserves every exterior graph. -/
def exteriorFourierMultiplier (S : Finset Index) (q : Index → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hq : ∀ n, ‖q n‖ ≤ M) : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  ((graphFourierMultiplier q M hM hq).comp (exteriorGraph 0 S).subtypeL).codRestrict
    (exteriorGraph 0 S) fun u => (mem_exteriorGraph 0 S _).mpr fun n hn => by
      rw [← graphFourierCoeff_equiv]
      change graphFourierCoeff n (graphFourierMultiplierLinear q M hq u.1) = 0
      rw [graphFourierMultiplierLinear_coeff, graphFourierCoeff_zero_of_mem S u n hn, mul_zero]

private theorem exteriorFourierMultiplier_coeff (S : Finset Index) (q : Index → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hq : ∀ n, ‖q n‖ ≤ M) (u : exteriorGraph 0 S) (n : Index) :
    graphFourierCoeff n (exteriorFourierMultiplier S q M hM hq u).1 = q n * graphFourierCoeff n u.1 :=
  graphFourierMultiplierLinear_coeff q M hq u.1 n

/-- A positive weight comparable to the reference graph weight. When only
exterior values are prescribed, one can use the reference weight on the
retained labels. -/
structure ComparableFourierWeight where
  weight : Index → ℝ
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  lower_le (n : Index) : lower * referenceFourierWeight n ≤ weight n
  le_upper (n : Index) : weight n ≤ upper * referenceFourierWeight n

namespace ComparableFourierWeight

variable (W : ComparableFourierWeight)

theorem weight_pos (n : Index) : 0 < W.weight n :=
  (mul_pos W.lower_pos (referenceFourierWeight_pos n)).trans_le (W.lower_le n)

/-- Convert a normalized graph coefficient to a physical coefficient. -/
def decodeFactor (n : Index) : ℝ := Real.sqrt (referenceFourierWeight n / W.weight n)

/-- Convert a physical coefficient to a normalized graph coefficient. -/
def encodeFactor (n : Index) : ℝ := Real.sqrt (W.weight n / referenceFourierWeight n)

private theorem decodeFactor_sq (n : Index) :
    W.decodeFactor n ^ 2 = referenceFourierWeight n / W.weight n :=
  Real.sq_sqrt (div_nonneg (referenceFourierWeight_pos n).le (W.weight_pos n).le)

private theorem encodeFactor_sq (n : Index) :
    W.encodeFactor n ^ 2 = W.weight n / referenceFourierWeight n :=
  Real.sq_sqrt (div_nonneg (W.weight_pos n).le (referenceFourierWeight_pos n).le)

private theorem factor_product (n : Index) : W.decodeFactor n * W.encodeFactor n = 1 := by
  have hd : 0 ≤ W.decodeFactor n := Real.sqrt_nonneg _
  have he : 0 ≤ W.encodeFactor n := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (mul_nonneg hd he) zero_le_one).mp
  rw [mul_pow, W.decodeFactor_sq, W.encodeFactor_sq, one_pow]
  field_simp [(W.weight_pos n).ne', (referenceFourierWeight_pos n).ne']

private theorem norm_decodeFactor_le (n : Index) :
    ‖(W.decodeFactor n : ℂ)‖ ≤ Real.sqrt (W.lower⁻¹) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ W.decodeFactor n from Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  exact (div_le_iff₀ (W.weight_pos n)).mpr ((le_inv_mul_iff₀ W.lower_pos).mpr (W.lower_le n))

private theorem norm_encodeFactor_le (n : Index) :
    ‖(W.encodeFactor n : ℂ)‖ ≤ Real.sqrt W.upper := by
  rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ W.encodeFactor n from Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((div_le_iff₀ (referenceFourierWeight_pos n)).mpr (W.le_upper n))

private def decodeExterior (S : Finset Index) : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  exteriorFourierMultiplier S (fun n => (W.decodeFactor n : ℂ)) (Real.sqrt W.lower⁻¹)
    (Real.sqrt_nonneg _) W.norm_decodeFactor_le

private def encodeExterior (S : Finset Index) : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  exteriorFourierMultiplier S (fun n => (W.encodeFactor n : ℂ)) (Real.sqrt W.upper)
    (Real.sqrt_nonneg _) W.norm_encodeFactor_le

private theorem decodeExterior_coeff (S : Finset Index) (u : exteriorGraph 0 S) (n : Index) :
    graphFourierCoeff n (W.decodeExterior S u).1 = (W.decodeFactor n : ℂ) * graphFourierCoeff n u.1 :=
  exteriorFourierMultiplier_coeff _ _ _ _ _ _ _

private theorem encodeExterior_coeff (S : Finset Index) (u : exteriorGraph 0 S) (n : Index) :
    graphFourierCoeff n (W.encodeExterior S u).1 = (W.encodeFactor n : ℂ) * graphFourierCoeff n u.1 :=
  exteriorFourierMultiplier_coeff _ _ _ _ _ _ _

/-- Diagonal chart from normalized graph coordinates to the physical
exterior graph. Its inverse uses the reciprocal multiplier. -/
def exteriorChart (S : Finset Index) : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S :=
  ContinuousLinearEquiv.equivOfInverse (W.decodeExterior S) (W.encodeExterior S)
    (fun u => Subtype.ext (graph_eq_of_coeff_eq (fun n => by
      have hn : (W.encodeFactor n : ℂ) * (W.decodeFactor n : ℂ) = 1 := by
        exact_mod_cast ((mul_comm _ _).trans (W.factor_product n))
      rw [W.encodeExterior_coeff, W.decodeExterior_coeff, ← mul_assoc, hn, one_mul])))
    (fun u => Subtype.ext (graph_eq_of_coeff_eq (fun n => by
      have hn : (W.decodeFactor n : ℂ) * (W.encodeFactor n : ℂ) = 1 := by
        exact_mod_cast W.factor_product n
      rw [W.decodeExterior_coeff, W.encodeExterior_coeff, ← mul_assoc, hn, one_mul])))

theorem exteriorChart_coeff (S : Finset Index) (u : exteriorGraph 0 S) (n : Index) :
    mFourierCoeff (formGraphValue 0 (W.exteriorChart S u).1) n =
      (W.decodeFactor n : ℂ) * mFourierCoeff (formGraphValue 0 u.1) n := by
  simp only [exteriorChart, ContinuousLinearEquiv.equivOfInverse_apply]
  simpa only [graphFourierCoeff_apply] using W.decodeExterior_coeff S u n

/-- The chart is an isometry for the prescribed Fourier-weighted norm on
the physical target. -/
theorem exteriorChart_norm_sq (S : Finset Index) (u : exteriorGraph 0 S) :
    ‖u‖ ^ 2 = ∑' n : {n : Index // n ∉ S},
      W.weight n.1 * ‖mFourierCoeff (formGraphValue 0 (W.exteriorChart S u).1) n.1‖ ^ 2 := by
  rw [exteriorGraph_norm_sq_eq_fourier_weight]
  refine tsum_congr fun n => ?_
  rw [W.exteriorChart_coeff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ W.decodeFactor n.1 from Real.sqrt_nonneg _),
    mul_pow, W.decodeFactor_sq, ← mul_assoc, mul_comm (W.weight n.1),
    div_mul_cancel₀ _ (W.weight_pos n.1).ne']

end ComparableFourierWeight

/-- The exterior compression in the normalized coordinates for `W`. The
adjoint on the left transports the underlying weak form. -/
def weightedExteriorCompression (W : ComparableFourierWeight) (A : Field) (hA : BoundedField A)
    (E : ℝ) (z : Fin 3 → ℂ) (S : Finset Index) : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  let J := (W.exteriorChart S).toContinuousLinearMap
  (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := exteriorGraph 0 S) J).comp
    ((complexExteriorCompression A hA E z S).comp J)

private theorem real_inner_adjoint_congruence {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J T : H →L[ℂ] H) (u : H) :
    (inner ℂ (J u) (T (J u))).re = (inner ℂ u (J.adjoint.comp (T.comp J) u)).re :=
  congrArg Complex.re (ContinuousLinearMap.adjoint_inner_right J u (T (J u))).symm

set_option maxHeartbeats 800000 in
/-- The sharp diagonal lower bound makes the normalized exterior operator
coercive with constant one. -/
theorem weightedExteriorCompression_coercive (W : ComparableFourierWeight) (A : Field)
    (hA : BoundedField A) (hs : ∀ x i j, A x i j = A x j i) {a B E h : ℝ}
    (hell : RealElliptic A a) (k b : Phase) (hB : ∀ x, imaginaryPhaseQuadratic A b x ≤ B)
    (hE : E ≤ h) (S : Finset Index)
    (hW : ∀ n ∉ S, W.weight n = a * modeWeight k n - B - h) :
    ComplexCoercive (H := exteriorGraph 0 S)
      (weightedExteriorCompression W A hA E (phaseWithImaginaryPart k b) S) 1 := by
  intro u
  rw [one_mul]
  let v := W.exteriorChart S u
  calc
    ‖u‖ ^ 2 = ∑' n : {n : Index // n ∉ S}, W.weight n.1 *
        ‖mFourierCoeff (formGraphValue 0 v.1) n.1‖ ^ 2 := W.exteriorChart_norm_sq S u
    _ = ∑' n : {n : Index // n ∉ S}, (a * modeWeight k n.1 - B - h) *
        ‖mFourierCoeff (formGraphValue 0 v.1) n.1‖ ^ 2 := tsum_congr fun n => by rw [hW n.1 n.2]
    _ ≤ (inner ℂ v (complexExteriorCompression A hA E (phaseWithImaginaryPart k b) S v)).re :=
      complexExteriorCompression_weighted_floor A hA hs hell k b hB hE S v
    _ = _ := by
      let J := (W.exteriorChart S).toContinuousLinearMap
      let T := complexExteriorCompression A hA E (phaseWithImaginaryPart k b) S
      change (inner ℂ (J u) (T (J u))).re = (inner ℂ u
        ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := exteriorGraph 0 S) J).comp
          (T.comp J) u)).re
      exact @real_inner_adjoint_congruence (exteriorGraph 0 S) _
        (Submodule.innerProductSpace (exteriorGraph 0 S)) _ J T u

/-- Class 64's exterior inverse has norm at most one in the normalized
coordinates. The same weight can be used at every energy below `h`. -/
theorem weightedExteriorCompression_inverse_bound (W : ComparableFourierWeight) (A : Field)
    (hA : BoundedField A) (hs : ∀ x i j, A x i j = A x j i) {a B E h : ℝ}
    (hell : RealElliptic A a) (k b : Phase) (hB : ∀ x, imaginaryPhaseQuadratic A b x ≤ B)
    (hE : E ≤ h) (S : Finset Index)
    (hW : ∀ n ∉ S, W.weight n = a * modeWeight k n - B - h) :
    ∃ D : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S,
      D.toContinuousLinearMap = weightedExteriorCompression W A hA E (phaseWithImaginaryPart k b) S ∧
        ‖D.symm.toContinuousLinearMap‖ ≤ 1 := by
  have hc := weightedExteriorCompression_coercive W A hA hs hell k b hB hE S hW
  refine ⟨hc.equiv zero_lt_one, rfl, ?_⟩
  have hnorm := hc.norm_inverse_le (show (0 : ℝ) < 1 from zero_lt_one)
  rw [inv_one] at hnorm
  exact hnorm

end PeriodicAcoustic
