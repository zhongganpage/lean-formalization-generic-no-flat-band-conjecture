import PeriodicAcoustic.HalfCellCutPoincare
import PeriodicAcoustic.BlochWaveCharacters
import PeriodicAcoustic.AxialResistanceFibre
import PeriodicAcoustic.ResidualTruncationPhysicalWeights
import PeriodicAcoustic.AffineRellichInputs

/-! Transport of the weighted half-cell estimates to the real weak Bloch
fibres. The two mean functionals include the nonperiodic phase factor. -/

noncomputable section

open Function MeasureTheory Set UnitAddTorus Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem torusProjection_preserves_wholeCell :
    MeasurePreserving torusProjection wholeCellProbability (volume : Measure Cell) := by
  have hm := torusProjection_quotient.continuous.measurable
  refine ⟨hm,Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hm,wholeCellProbability_eq_restrict]
  symm
  change (∫⁻ x : Cell, f x) = ∫⁻ x in {x : Phase | ∀ i, x i ∈ Ioc 0 1},
    f (fun i => (x i : UnitAddCircle))
  convert! UnitAddTorus.lintegral_preimage f (0 : Phase) using 1
  simp only [Pi.zero_apply,zero_add]

abbrev PhysicalCubeL2 := Lp ℂ 2 wholeCellProbability

def physicalCubeRestriction (k : Phase) : CellL2 →ₗᵢ[ℂ] PhysicalCubeL2 :=
  (unitModulusL2Equiv (μ := wholeCellProbability) (blochGaugeValue (-k))
      (blochGaugeValue_continuous.comp (continuous_const.prodMk continuous_id)).measurable
      (blochGaugeValue_norm (-k))).toLinearIsometry.comp
    (Lp.compMeasurePreservingₗᵢ ℂ torusProjection torusProjection_preserves_wholeCell)

theorem physicalCubeRestriction_ae (k : Phase) (u : CellL2) :
    (physicalCubeRestriction k u : Phase → ℂ) =ᵐ[wholeCellProbability]
      fun x => blochGaugeValue (-k) x * u (torusProjection x) := by
  let v := Lp.compMeasurePreservingₗᵢ ℂ torusProjection torusProjection_preserves_wholeCell u
  have hv := Lp.coeFn_compMeasurePreserving u torusProjection_preserves_wholeCell
  have h := unitModulusL2Equiv_ae (μ := wholeCellProbability) (blochGaugeValue (-k))
    (blochGaugeValue_continuous.comp (continuous_const.prodMk continuous_id)).measurable
    (blochGaugeValue_norm (-k)) v
  filter_upwards [h,hv] with x hx hy
  change physicalCubeRestriction k u x = blochGaugeValue (-k) x * v x at hx
  rw [hx]
  congr 1

private def halfCellTest (j : Fin 2) : PhysicalCubeL2 :=
  ((memLp_const (μ := wholeCellProbability) (p := 2) (1 : ℂ)).indicator
      (measurableSet_halfCellRegion j)).toLp _

private theorem halfCellTest_ae (j : Fin 2) :
    (halfCellTest j : Phase → ℂ) =ᵐ[wholeCellProbability]
      (halfCellRegion j).indicator (fun _ => 1) :=
  MemLp.coeFn_toLp _

/-- Twice the integral of the physical value over a half-cell, expressed as
a bounded linear functional on the periodic-gauge `L²` value. -/
def physicalHalfCellMean (k : Phase) (j : Fin 2) : CellL2 →L[ℂ] ℂ :=
  (2 : ℂ) • (innerSL ℂ (halfCellTest j)).comp (physicalCubeRestriction k).toContinuousLinearMap

theorem physicalHalfCellMean_eq_integral (k : Phase) (j : Fin 2) (u : CellL2) :
    physicalHalfCellMean k j u = ∫ x, physicalCubeRestriction k u x ∂halfCellProbability j := by
  rw [halfCellProbability_eq_restrict,integral_smul_measure]
  rw [ENNReal.toReal_ofNat]
  change (2 : ℂ)*inner ℂ (halfCellTest j) (physicalCubeRestriction k u) =
    (2 : ℝ) • (∫ x in halfCellRegion j, physicalCubeRestriction k u x ∂wholeCellProbability)
  rw [Complex.real_smul,L2.inner_def]
  congr 1
  rw [← integral_indicator (measurableSet_halfCellRegion j)]
  apply integral_congr_ae
  filter_upwards [halfCellTest_ae j] with x hx
  rw [hx]
  by_cases h : x ∈ halfCellRegion j <;> simp [Set.indicator,h,RCLike.inner_apply]

/-- Finite physical-gauge superposition of real-phase Bloch modes. -/
def physicalCubePolynomial (k : Phase) (S : Finset Index) (c : Index → ℂ) (x : Phase) : ℂ :=
  ∑ n ∈ S, c n * blochGauge (-momentum k n) x

theorem physicalCubePolynomial_continuous (k : Phase) (S : Finset Index) (c : Index → ℂ) :
    Continuous (physicalCubePolynomial k S c) := by
  unfold physicalCubePolynomial blochGauge blochDot
  fun_prop

theorem physicalCubePolynomial_norm_le (k : Phase) (S : Finset Index) (c : Index → ℂ)
    (x : Phase) : ‖physicalCubePolynomial k S c x‖ ≤ ∑ n ∈ S, ‖c n‖ := by
  unfold physicalCubePolynomial
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ => ?_)
  simp only [norm_mul,← blochGaugeValue_eq,blochGaugeValue_norm,mul_one]

theorem physicalCubeRestriction_polynomial_ae (k : Phase) (S : Finset Index)
    (c : Index → ℂ) :
    (physicalCubeRestriction k (fourierPolynomial S c) : Phase → ℂ) =ᵐ[wholeCellProbability]
      physicalCubePolynomial k S c := by
  filter_upwards [physicalCubeRestriction_ae k (fourierPolynomial S c),
    torusProjection_preserves_wholeCell.quasiMeasurePreserving.ae (AxialResistance.polynomial_ae S c)]
    with x hx hp
  simp only [hx,hp,scalarFourierValue,physicalCubePolynomial]
  simp_rw [blochGauge_neg_momentum,← blochGaugeValue_eq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem mode_coordinate_derivative (k : Phase) (n : Index)
    (i : Fin 3) (x : Phase) (t : ℝ) :
    HasDerivAt (fun s => blochGauge (-momentum k n) (update x i s))
      (Complex.I*(momentum k n i : ℂ)*blochGauge (-momentum k n) (update x i t)) t := by
  let m := -momentum k n
  have h (j : Fin 3) :
      HasDerivAt (fun s => m j * update x i s j) (if j = i then m i else 0) t := by
    by_cases hj : j = i
    · subst j
      simpa only [update_self,↓reduceIte,mul_one,id] using (hasDerivAt_id t).const_mul (m i)
    · simp only [update_of_ne hj,hj,↓reduceIte]
      exact hasDerivAt_const t _
  have hdot := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h j
  simp only [Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at hdot
  have hExp := (hdot.ofReal_comp.const_mul (-Complex.I)).cexp
  change HasDerivAt (fun s => blochGauge m (update x i s))
    (blochGauge m (update x i t)*(-Complex.I*(m i : ℂ))) t at hExp
  convert hExp using 1
  simp only [m,Pi.neg_apply,Complex.ofReal_neg,neg_mul,mul_neg,neg_neg,mul_assoc,mul_comm]

theorem physicalCubePolynomial_coordinate_derivative (k : Phase) (S : Finset Index)
    (c : Index → ℂ) (i : Fin 3) (x : Phase) (t : ℝ) :
    HasDerivAt (fun s => physicalCubePolynomial k S c (update x i s))
      (Complex.I*physicalCubePolynomial k S (fun n => (momentum k n i : ℂ)*c n)
        (update x i t)) t := by
  have h := HasDerivAt.fun_sum (u := S) fun n _ =>
    (mode_coordinate_derivative k n i x t).const_mul (c n)
  change HasDerivAt (fun s => physicalCubePolynomial k S c (update x i s))
    (∑ n ∈ S, c n*(Complex.I*(momentum k n i : ℂ)*blochGauge (-momentum k n) (update x i t))) t at h
  have he : Complex.I*physicalCubePolynomial k S (fun n => (momentum k n i : ℂ)*c n)
      (update x i t) = ∑ n ∈ S, c n*(Complex.I*(momentum k n i : ℂ)*
        blochGauge (-momentum k n) (update x i t)) := by
    simp only [physicalCubePolynomial,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  exact h

/-- The torus representative in the half-open cube `(0,1]³`. -/
def cubeRepresentative (x : Cell) : Phase :=
  (measurableEquivPiIoc (0 : Phase) x).val

private theorem measurable_cubeRepresentative : Measurable cubeRepresentative :=
  measurable_subtype_coe.comp (measurableEquivPiIoc (0 : Phase)).measurable

private theorem cubeRepresentative_projection_ae :
    (fun x => cubeRepresentative (torusProjection x)) =ᵐ[wholeCellProbability] id := by
  rw [wholeCellProbability_eq_restrict]
  have hs : MeasurableSet {x : Phase | ∀ i, x i ∈ Ioc (0 : ℝ) 1} :=
    MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  filter_upwards [ae_restrict_mem hs] with x hx
  let y : {z : Phase // ∀ i, z i ∈ Ioc ((0 : Phase) i) ((0 : Phase) i+1)} :=
    ⟨x, fun i => by simpa only [Pi.zero_apply,zero_add] using hx i⟩
  exact congrArg Subtype.val ((measurableEquivPiIoc (0 : Phase)).apply_symm_apply y)

/-- The diagonal cut comparison field on the weak Bloch torus. -/
def halfCellCutField (x : Cell) (i j : Fin 3) : ℝ :=
  if i = j then halfCellCutWeight i (cubeRepresentative x i) else 0

private theorem measurable_halfCellCutWeight (i : Fin 3) : Measurable (halfCellCutWeight i) := by
  change Measurable (fun t => halfCellCutWeight i t)
  by_cases hi : i = 0
  · simp only [halfCellCutWeight,hi,↓reduceIte]
    fun_prop
  · simp only [halfCellCutWeight,hi,↓reduceIte]
    fun_prop

private theorem measurable_halfCellCutWeight_cell (i : Fin 3) :
    Measurable (fun x : Cell => halfCellCutWeight i (cubeRepresentative x i)) :=
  (measurable_halfCellCutWeight i).comp ((measurable_pi_apply i).comp measurable_cubeRepresentative)

theorem halfCellCutField_bounded : BoundedField halfCellCutField := by
  constructor
  · intro i j
    by_cases h : i = j
    · simpa only [halfCellCutField,h,↓reduceIte] using
        (measurable_halfCellCutWeight_cell i).aestronglyMeasurable
    · simp only [halfCellCutField,h,↓reduceIte]
      exact aestronglyMeasurable_const
  · refine ⟨1, fun i j => Eventually.of_forall fun x => ?_⟩
    by_cases h : i = j
    · subst j
      have hb := halfCellCutWeight_bounds i (cubeRepresentative x i)
      simpa only [halfCellCutField,↓reduceIte,abs_of_nonneg hb.1] using hb.2
    · simp [halfCellCutField,h]

private theorem integrable_halfCellCutEnergy (i : Fin 3) (v : CellL2) :
    Integrable (fun x => halfCellCutWeight i (cubeRepresentative x i)*‖v x‖^2) := by
  have hi := (Lp.memLp v).integrable_norm_pow (by decide : 2 ≠ 0)
  exact hi.bdd_mul (measurable_halfCellCutWeight_cell i).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      have hb := halfCellCutWeight_bounds i (cubeRepresentative x i)
      simpa only [Real.norm_of_nonneg hb.1] using hb.2)

theorem halfCellCutField_weakForm_re {k : Phase} (u : FormVector k) :
    (weakForm halfCellCutField u u).re =
      ∑ i, ∫ x, halfCellCutWeight i (cubeRepresentative x i)*‖u.grad i x‖^2 := by
  let E (i : Fin 3) (x : Cell) := halfCellCutWeight i (cubeRepresentative x i)*‖u.grad i x‖^2
  have hpoint (x : Cell) :
      pairing halfCellCutField x (fun i => u.grad i x) (fun i => u.grad i x) =
        ∑ i, (E i x : ℂ) := by
    unfold pairing
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [E,halfCellCutField,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
    · intro j _ hj
      simp [halfCellCutField,Ne.symm hj]
    · simp
  simp_rw [weakForm,hpoint]
  rw [integral_finsetSum _ (fun i _ => (integrable_halfCellCutEnergy i (u.grad i)).ofReal)]
  simp only [integral_complex_ofReal,Complex.re_sum,Complex.ofReal_re]
  rfl

private theorem cube_norm_sq (v : PhysicalCubeL2) :
    ‖v‖^2 = ∫ x, ‖v x‖^2 ∂wholeCellProbability := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner v v)]
  simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]

private theorem halfCell_absolutelyContinuous (j : Fin 2) :
    halfCellProbability j ≪ wholeCellProbability := by
  rw [halfCellProbability_eq_restrict]
  exact Measure.absolutelyContinuous_restrict.smul_left _

private theorem halfCellCutField_truncate_poincare {k : Phase} (u : FormVector k)
    (S : Finset Index) :
    let v := truncateFormVector k S u
    (Real.pi^2/4)*(‖v.val‖^2 -
      (‖physicalHalfCellMean k 0 v.val‖^2+‖physicalHalfCellMean k 1 v.val‖^2)/2) ≤
      (weakForm halfCellCutField v v).re := by
  let v := truncateFormVector k S u
  let F := physicalCubePolynomial k S (mFourierCoeff u.val)
  let D (i : Fin 3) (x : Phase) := Complex.I*physicalCubePolynomial k S (mFourierCoeff (u.grad i)) x
  have hF : Measurable F := (physicalCubePolynomial_continuous k S _).measurable
  have hD (i : Fin 3) : Continuous (D i) :=
    continuous_const.mul (physicalCubePolynomial_continuous k S _)
  have hd (i : Fin 3) (x : Phase) (t : ℝ) :
      HasDerivAt (fun s => F (update x i s)) (D i (update x i t)) t := by
    have h := physicalCubePolynomial_coordinate_derivative k S (mFourierCoeff u.val) i x t
    have hgrad : mFourierCoeff (u.grad i) =
        (fun n => (momentum k n i : ℂ)*mFourierCoeff u.val n) :=
      funext (u.grad_coeff i)
    simpa only [D,F,hgrad] using h
  have hb (i : Fin 3) (x : Phase) : ‖D i x‖ ≤ ∑ j, ∑ n ∈ S, ‖mFourierCoeff (u.grad j) n‖ := by
    have h := physicalCubePolynomial_norm_le k S (mFourierCoeff (u.grad i)) x
    rw [show ‖D i x‖ = ‖physicalCubePolynomial k S (mFourierCoeff (u.grad i)) x‖ by
      simp [D]]
    exact h.trans (Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg (fun n _ => norm_nonneg (mFourierCoeff (u.grad j) n)))
      (Finset.mem_univ i))
  have ht := sineSquared_poincare_twoCuts F D hF hD hd (physicalCubePolynomial_norm_le k S _) hb
  have hFae : (physicalCubeRestriction k v.val : Phase → ℂ) =ᵐ[wholeCellProbability] F :=
    physicalCubeRestriction_polynomial_ae k S _
  have hnorm : (∫ x, ‖F x‖^2 ∂wholeCellProbability) = ‖v.val‖^2 := by
    rw [← (physicalCubeRestriction k).norm_map v.val, cube_norm_sq]
    exact integral_congr_ae (hFae.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h.symm)
  have hmean (j : Fin 2) :
      (∫ x, F x ∂halfCellProbability j) = physicalHalfCellMean k j v.val := by
    rw [physicalHalfCellMean_eq_integral]
    exact integral_congr_ae ((halfCell_absolutelyContinuous j).ae_le hFae.symm)
  have henergy (i : Fin 3) :
      (∫ x, halfCellCutWeight i (x i)*‖D i x‖^2 ∂wholeCellProbability) =
        ∫ x, halfCellCutWeight i (cubeRepresentative x i)*‖v.grad i x‖^2 := by
    let g := v.grad i
    have hpoly : (physicalCubeRestriction k g : Phase → ℂ) =ᵐ[wholeCellProbability]
        physicalCubePolynomial k S (mFourierCoeff (u.grad i)) :=
      physicalCubeRestriction_polynomial_ae k S _
    have hphys := physicalCubeRestriction_ae k g
    have hJ := integrable_halfCellCutEnergy i g
    let J (x : Cell) := halfCellCutWeight i (cubeRepresentative x i)*‖g x‖^2
    have hmapped : AEStronglyMeasurable J (Measure.map torusProjection wholeCellProbability) := by
      rw [torusProjection_preserves_wholeCell.map_eq]
      exact hJ.aestronglyMeasurable
    calc
      _ = ∫ x, J (torusProjection x) ∂wholeCellProbability := by
        apply integral_congr_ae
        filter_upwards [hpoly,hphys,cubeRepresentative_projection_ae] with x hp hg hx
        dsimp only [J,id] at hx ⊢
        simp only [D,← hp,hg,norm_mul,Complex.norm_I,blochGaugeValue_norm,one_mul,hx]
      _ = ∫ x, J x ∂Measure.map torusProjection wholeCellProbability :=
        (integral_map torusProjection_preserves_wholeCell.measurable.aemeasurable hmapped).symm
      _ = _ := by rw [torusProjection_preserves_wholeCell.map_eq]
  change (Real.pi^2/4)*(‖v.val‖^2 -
    (‖physicalHalfCellMean k 0 v.val‖^2+‖physicalHalfCellMean k 1 v.val‖^2)/2) ≤
      (weakForm halfCellCutField v v).re
  rw [halfCellCutField_weakForm_re]
  simpa only [hnorm,hmean,henergy] using ht

/-- For every weak form vector, the cut energy controls all of the mass
except its two physical half-cell means, with the exact factor `π²/4`. -/
theorem halfCellCutField_weakForm_poincare {k : Phase} (u : FormVector k) :
    (Real.pi^2/4)*(‖u.val‖^2 -
      (‖physicalHalfCellMean k 0 u.val‖^2+‖physicalHalfCellMean k 1 u.val‖^2)/2) ≤
      (weakForm halfCellCutField u u).re := by
  have hv := tendsto_truncate_val k u
  have h0 := ((physicalHalfCellMean k 0).continuous.continuousAt.tendsto.comp hv).norm.pow 2
  have h1 := ((physicalHalfCellMean k 1).continuous.continuousAt.tendsto.comp hv).norm.pow 2
  have hl := ((hv.norm.pow 2).sub ((h0.add h1).div_const 2)).const_mul (Real.pi^2/4)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_weakForm_truncateBoth halfCellCutField halfCellCutField_bounded k u u)
  exact le_of_tendsto_of_tendsto hl hr
    (Eventually.of_forall fun S => halfCellCutField_truncate_poincare u S)

/-- The two observations on the common weak-form chart. -/
def physicalHalfCellObservations (k : Phase) : formGraph 0 →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi fun j =>
    (physicalHalfCellMean k j).toLinearMap.comp (formGraphValue 0).toLinearMap

theorem halfCellCutField_weakForm_le (A : Field) (hA : BoundedField A) {k : Phase}
    (hcmp : RealElliptic (affineField A halfCellCutField (-1)) 0) (u : FormVector k) :
    (weakForm halfCellCutField u u).re ≤ (weakForm A u u).re := by
  have h := weakForm_floor (affineField_bounded A halfCellCutField hA halfCellCutField_bounded (-1))
    hcmp u
  rw [affineField_weakForm A halfCellCutField hA halfCellCutField_bounded] at h
  simp only [zero_mul,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,
    Complex.add_re,Complex.neg_re] at h
  linarith only [h]

/-- A tensor dominating the cut field has a `π²/4` form lower bound on
the simultaneous kernel of the two physical means. -/
theorem halfCellCutField_chart_complement (A : Field) (hA : BoundedField A) (k : Phase)
    (hcmp : RealElliptic (affineField A halfCellCutField (-1)) 0)
    (g : formGraph 0) (hg : physicalHalfCellObservations k g = 0) :
    let u := fibreChart k g
    (Real.pi^2/4)*‖u.val‖^2 ≤ (weakForm A u u).re := by
  let u := fibreChart k g
  have hzero (j : Fin 2) : physicalHalfCellMean k j u.val = 0 := by
    have h := congrFun hg j
    rw [show u.val = formGraphValue 0 g from chart_value k g]
    exact h
  have hp := halfCellCutField_weakForm_poincare u
  simp only [hzero,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero,
    zero_div,sub_zero] at hp
  exact hp.trans (halfCellCutField_weakForm_le A hA hcmp u)

end PeriodicAcoustic
