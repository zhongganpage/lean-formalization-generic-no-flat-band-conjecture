import PeriodicAcoustic.CornerFreeShells
import PeriodicAcoustic.ClassicalChartCharacters
import PeriodicAcoustic.PhysicalAnalyticPersistence

/-! The `C¹` gluing of an antiperiodic axial profile and its realization
in the actual weak Bloch form graph. -/

noncomputable section

open Function Filter MeasureTheory Set UnitAddTorus
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem circlePullback_periodic {E : Type*} (f : UnitAddCircle → E) :
    Periodic (fun t : ℝ => f (t : UnitAddCircle)) 1 := by
  intro t
  change f ((t+1 : ℝ) : UnitAddCircle) = f (t : UnitAddCircle)
  rw [AddCircle.coe_add_period]

/-- The unit-circle lift takes the given values on the complete closed cell
when the two endpoint values match. -/
theorem unitCircleLift_eval_Icc {E : Type*} {a : ℝ} {f : ℝ → E}
    (hf : f a = f (a+1)) {t : ℝ} (ht : t ∈ Icc a (a+1)) :
    AddCircle.liftIoc (1 : ℝ) a f (t : UnitAddCircle) = f t := by
  rcases ht.1.eq_or_lt with he | hlt
  · subst t
    rw [AddCircle.liftIoc_eq_liftIco hf]
    exact AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩
  · exact AddCircle.liftIoc_coe_apply ⟨hlt,ht.2⟩

/-- Matching endpoint derivatives allow the circle lift to be differentiated
also at the seam. The derivative is the lift of the given interval derivative. -/
theorem unitCircleLift_hasDerivAt {a : ℝ} (f d : ℝ → ℂ)
    (hf : f a = f (a+1)) (hd : d a = d (a+1))
    (hder : ∀ t ∈ Icc a (a+1), HasDerivWithinAt f (d t) (Icc a (a+1)) t) (t : ℝ) :
    HasDerivAt (fun t : ℝ => AddCircle.liftIoc (1 : ℝ) a f (t : UnitAddCircle))
      (AddCircle.liftIoc (1 : ℝ) a d (t : UnitAddCircle)) t := by
  let F := AddCircle.liftIoc (1 : ℝ) a f
  let D := AddCircle.liftIoc (1 : ℝ) a d
  let g (s : ℝ) := F (s : UnitAddCircle)
  have hgper : Periodic g 1 := circlePullback_periodic F
  have hwithin (s : ℝ) (hs : s ∈ Icc a (a+1)) :
      HasDerivWithinAt g (d s) (Icc a (a+1)) s :=
    (hder s hs).congr_of_mem (fun _ hx => unitCircleLift_eval_Icc hf hx) hs
  have hseamRight := hwithin a (⟨le_rfl,by linarith⟩ : a ∈ Icc a (a+1))
  have hb := hwithin (a+1) (⟨by linarith,le_rfl⟩ : a+1 ∈ Icc a (a+1))
  have hseamLeft : HasDerivWithinAt g (d a) (Icc (a-1) a) a := by
    have ht : HasDerivWithinAt (fun s : ℝ => s+1) 1 (Icc (a-1) a) a :=
      ((hasDerivAt_id a).add_const 1).hasDerivWithinAt
    have htM : MapsTo (fun s : ℝ => s+1) (Icc (a-1) a) (Icc a (a+1)) :=
      fun _ hs => ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have h := hb.scomp a ht htM
    have hEq : (fun s => g (s+1)) = g := funext hgper
    simpa only [Function.comp_def,one_smul,hEq,← hd] using h
  have hseam : HasDerivAt g (d a) a := by
    apply (hseamLeft.union hseamRight).hasDerivAt
    exact mem_of_superset (Ioo_mem_nhds (by linarith : a-1<a) (by linarith : a<a+1))
      (Ioo_subset_Icc_self.trans Icc_subset_Icc_union_Icc)
  have hlocal (s : ℝ) (hs : s ∈ Ico a (a+1)) :
      HasDerivAt g (D (s : UnitAddCircle)) s := by
    rw [show D (s : UnitAddCircle)=d s from unitCircleLift_eval_Icc hd ⟨hs.1,hs.2.le⟩]
    rcases hs.1.eq_or_lt with he | hlt
    · subst s
      exact hseam
    · exact (hwithin s ⟨hlt.le,hs.2.le⟩).hasDerivAt
        (mem_of_superset (Ioo_mem_nhds hlt hs.2) Ioo_subset_Icc_self)
  let n : ℤ := ⌊t-a⌋
  let y := t-(n : ℝ)
  have hy : y ∈ Ico a (a+1) := by
    constructor
    · dsimp [y,n]; linarith only [Int.floor_le (t-a)]
    · dsimp [y,n]; linarith only [Int.lt_floor_add_one (t-a)]
  have hshift (H : UnitAddCircle → ℂ) (s : ℝ) :
      H ((s-(n : ℝ) : ℝ) : UnitAddCircle) = H (s : UnitAddCircle) := by
    simpa only [mul_one] using (circlePullback_periodic H).sub_int_mul_eq (x := s) n
  have ht : HasDerivAt (fun s : ℝ => s-(n : ℝ)) 1 t := (hasDerivAt_id t).sub_const _
  have h := (hlocal y hy).scomp t ht
  change HasDerivAt (fun s => F ((s-(n : ℝ) : ℝ) : UnitAddCircle))
    (1 • D ((t-(n : ℝ) : ℝ) : UnitAddCircle)) t at h
  simpa only [hshift,one_smul] using h

/-- A one-dimensional physical-gauge profile on a closed cell of length one.
Both traces are antiperiodic at its endpoints. -/
structure AntiperiodicProfile (a : ℝ) where
  F : ℝ → ℂ
  D : ℝ → ℂ
  continuousOn_F : ContinuousOn F (Icc a (a+1))
  continuousOn_D : ContinuousOn D (Icc a (a+1))
  derivative : ∀ t ∈ Icc a (a+1), HasDerivWithinAt F (D t) (Icc a (a+1)) t
  value_end : F (a+1) = -F a
  derivative_end : D (a+1) = -D a

namespace AntiperiodicProfile

/-- The unimodular multiplier taking the physical antiperiodic gauge
to the periodic gauge. -/
def gauge (t : ℝ) : ℂ := Complex.exp ((-Complex.I * (Real.pi : ℂ))*(t : ℂ))

theorem gauge_continuous : Continuous gauge := by unfold gauge; fun_prop

@[simp] theorem gauge_norm (t : ℝ) : ‖gauge t‖ = 1 := by
  simp [gauge,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem gauge_add_one (t : ℝ) : gauge (t+1) = -gauge t := by
  have hs : Complex.exp (-Complex.I*(Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I*(Real.pi : ℂ) = -((Real.pi : ℂ)*Complex.I) by ring,
      Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one]
  simp only [gauge,Complex.ofReal_add,Complex.ofReal_one,mul_add,mul_one,
    Complex.exp_add,hs,mul_neg,mul_one]

theorem gauge_hasDerivAt (t : ℝ) :
    HasDerivAt gauge ((-Complex.I*(Real.pi : ℂ))*gauge t) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).const_mul (-Complex.I*(Real.pi : ℂ))).cexp
  change HasDerivAt gauge (gauge t*((-Complex.I*(Real.pi : ℂ))*1)) t at h
  simpa only [mul_one,mul_comm (gauge t)] using h

variable {a : ℝ} (p : AntiperiodicProfile a)

private def gaugedValue (t : ℝ) : ℂ := gauge t*p.F t

private def gaugedAxial (t : ℝ) : ℂ := -Complex.I*(gauge t*p.D t)

private def gaugedDerivative (t : ℝ) : ℂ :=
  (-Complex.I*(Real.pi : ℂ)*gauge t)*p.F t + gauge t*p.D t

private theorem gaugedValue_match : p.gaugedValue a = p.gaugedValue (a+1) := by
  simp [gaugedValue,p.value_end,gauge_add_one]

private theorem gaugedAxial_match : p.gaugedAxial a = p.gaugedAxial (a+1) := by
  simp [gaugedAxial,p.derivative_end,gauge_add_one]

private theorem gaugedDerivative_match : p.gaugedDerivative a = p.gaugedDerivative (a+1) := by
  simp [gaugedDerivative,p.value_end,p.derivative_end,gauge_add_one]

def circleValue : UnitAddCircle → ℂ := AddCircle.liftIoc (1 : ℝ) a p.gaugedValue

def circleAxial : UnitAddCircle → ℂ := AddCircle.liftIoc (1 : ℝ) a p.gaugedAxial

def circleDerivative : UnitAddCircle → ℂ := AddCircle.liftIoc (1 : ℝ) a p.gaugedDerivative

theorem circleValue_eval {t : ℝ} (ht : t ∈ Icc a (a+1)) :
    p.circleValue (t : UnitAddCircle) = gauge t*p.F t :=
  unitCircleLift_eval_Icc p.gaugedValue_match ht

theorem circleAxial_eval {t : ℝ} (ht : t ∈ Icc a (a+1)) :
    p.circleAxial (t : UnitAddCircle) = -Complex.I*(gauge t*p.D t) :=
  unitCircleLift_eval_Icc p.gaugedAxial_match ht

theorem circleValue_continuous : Continuous p.circleValue :=
  AddCircle.liftIoc_continuous p.gaugedValue_match (gauge_continuous.continuousOn.mul p.continuousOn_F)

theorem circleAxial_continuous : Continuous p.circleAxial :=
  AddCircle.liftIoc_continuous p.gaugedAxial_match
    (continuousOn_const.mul (gauge_continuous.continuousOn.mul p.continuousOn_D))

theorem circleDerivative_continuous : Continuous p.circleDerivative :=
  AddCircle.liftIoc_continuous p.gaugedDerivative_match
    (((continuousOn_const.mul gauge_continuous.continuousOn).mul p.continuousOn_F).add
      (gauge_continuous.continuousOn.mul p.continuousOn_D))

theorem circleValue_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => p.circleValue (s : UnitAddCircle))
      (p.circleDerivative (t : UnitAddCircle)) t := by
  apply unitCircleLift_hasDerivAt _ _ p.gaugedValue_match p.gaugedDerivative_match
  intro s hs
  exact ((gauge_hasDerivAt s).hasDerivWithinAt.mul (p.derivative s hs)).congr_deriv (by
    unfold gaugedDerivative
    ring)

/-- The circle representatives for the ordinary and shifted derivatives agree
by the gauge product rule. -/
theorem circleAxial_eq_shifted (z : UnitAddCircle) :
    -Complex.I*p.circleDerivative z + (Real.pi : ℂ)*p.circleValue z = p.circleAxial z := by
  let y := AddCircle.equivIoc (1 : ℝ) a z
  have ht : (y : ℝ) ∈ Icc a (a+1) := ⟨y.2.1.le,y.2.2⟩
  rw [← show ((y : ℝ) : UnitAddCircle) = z from AddCircle.coe_equivIoc,
    p.circleAxial_eval ht,p.circleValue_eval ht]
  rw [show p.circleDerivative ((y : ℝ) : UnitAddCircle) = p.gaugedDerivative y from
    unitCircleLift_eval_Icc p.gaugedDerivative_match ht]
  unfold gaugedDerivative
  linear_combination ((Real.pi : ℂ)*gauge y*p.F y)*Complex.I_sq

private def cellValue : C(Cell, ℂ) :=
  ⟨fun x => p.circleValue (x 0),p.circleValue_continuous.comp (continuous_apply 0)⟩

private def cellDerivative (j : Fin 3) : C(Cell, ℂ) :=
  if j = 0 then
    ⟨fun x => p.circleDerivative (x 0),p.circleDerivative_continuous.comp (continuous_apply 0)⟩
  else 0

private theorem cellValue_hasDerivAt (j : Fin 3) (x : Cell) (t : ℝ) :
    HasDerivAt (fun s : ℝ => p.cellValue (x+coordinateShift j s))
      (p.cellDerivative j (x+coordinateShift j t)) t := by
  by_cases hj : j = 0
  · subst j
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    have hcoord (s : ℝ) :
        (torusProjection y+coordinateShift 0 s) 0 = ((y 0+s : ℝ) : UnitAddCircle) := by
      simp [torusProjection,coordinateShift]
    have hlin : HasDerivAt (fun s : ℝ => y 0+s) 1 t := (hasDerivAt_id t).const_add _
    have h := (p.circleValue_hasDerivAt (y 0+t)).scomp t hlin
    simpa only [cellValue,cellDerivative,↓reduceIte,ContinuousMap.coe_mk,
      hcoord,Function.comp_def,one_smul] using h
  · have hcoord (s : ℝ) : (x+coordinateShift j s) 0=x 0 := by
      simp [coordinateShift,Pi.single_eq_of_ne (Ne.symm hj)]
    simpa only [cellValue,cellDerivative,hj,↓reduceIte,ContinuousMap.coe_mk,
      ContinuousMap.zero_apply,hcoord] using hasDerivAt_const t (p.circleValue (x 0))

/-- The actual shifted Fourier graph of the antiperiodic axial profile. -/
def graph : formGraph (halfPeriodPhase 1) :=
  Classical.choose (exists_graph_of_classical_derivatives (halfPeriodPhase 1) p.cellValue
    p.cellDerivative p.cellValue_hasDerivAt)

theorem graph_value_ae :
    ∀ᵐ x ∂(volume : Measure Cell),
      formGraphValue (halfPeriodPhase 1) p.graph x = p.circleValue (x 0) :=
  (Classical.choose_spec (exists_graph_of_classical_derivatives (halfPeriodPhase 1) p.cellValue
    p.cellDerivative p.cellValue_hasDerivAt)).1

private theorem graph_grad_classical_ae (j : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Cell),
      formGraphGrad (halfPeriodPhase 1) j p.graph x =
        -Complex.I*p.cellDerivative j x + (halfPeriodPhase 1 j : ℂ)*p.cellValue x :=
  (Classical.choose_spec (exists_graph_of_classical_derivatives (halfPeriodPhase 1) p.cellValue
    p.cellDerivative p.cellValue_hasDerivAt)).2 j

theorem graph_axial_ae :
    ∀ᵐ x ∂(volume : Measure Cell),
      formGraphGrad (halfPeriodPhase 1) 0 p.graph x = p.circleAxial (x 0) := by
  filter_upwards [p.graph_grad_classical_ae 0] with x hx
  rw [hx]
  change -Complex.I*p.circleDerivative (x 0)+(halfPeriodPhase 1 0 : ℂ)*p.circleValue (x 0) = _
  simpa [halfPeriodPhase] using p.circleAxial_eq_shifted (x 0)

theorem graph_transverse_zero (j : Fin 3) (hj : j ≠ 0) :
    formGraphGrad (halfPeriodPhase 1) j p.graph = 0 := by
  have hk : halfPeriodPhase 1 j = 0 := by
    unfold halfPeriodPhase
    have hj' : ¬j.val < (1 : Fin 4).val := by
      intro h
      apply hj
      apply Fin.ext
      change j.val < 1 at h
      omega
    simp only [hj',↓reduceIte]
  apply Lp.ext
  filter_upwards [p.graph_grad_classical_ae j,Lp.coeFn_zero ℂ 2 (volume : Measure Cell)] with x hx h0
  simp only [hx,h0,cellDerivative,hj,↓reduceIte,ContinuousMap.zero_apply,hk,
    Complex.ofReal_zero,mul_zero,zero_mul,add_zero,Pi.zero_apply]

def formVector : FormVector (halfPeriodPhase 1) :=
  formGraphEquiv (halfPeriodPhase 1) p.graph

def chartGraph : formGraph 0 := formGraphShift (halfPeriodPhase 1) 0 p.graph

@[simp] theorem fibreChart_chartGraph :
    fibreChart (halfPeriodPhase 1) p.chartGraph = p.formVector := by
  change formGraphEquiv _ (formGraphShift 0 (halfPeriodPhase 1) p.chartGraph) = _
  congr 1
  unfold chartGraph
  rw [← formGraphShift_symm,ContinuousLinearEquiv.symm_apply_apply]

theorem formVector_value_ae :
    ∀ᵐ x ∂(volume : Measure Cell), p.formVector.val x = p.circleValue (x 0) :=
  p.graph_value_ae

theorem formVector_axial_ae :
    ∀ᵐ x ∂(volume : Measure Cell), p.formVector.grad 0 x = p.circleAxial (x 0) :=
  p.graph_axial_ae

theorem formVector_transverse_zero (j : Fin 3) (hj : j ≠ 0) :
    p.formVector.grad j = 0 :=
  p.graph_transverse_zero j hj

private theorem circle_integral_eq_interval (f : UnitAddCircle → ℝ) :
    (∫ z : UnitAddCircle, f z) = ∫ t in a..a+1, f (t : UnitAddCircle) := by
  change (∫ z, f z ∂AddCircle.haarAddCircle) = _
  symm
  simpa only [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] using
    AddCircle.intervalIntegral_preimage (1:ℝ) a f

/-- The `L²` mass of the fibre value is its one-dimensional physical mass. -/
theorem formVector_mass :
    ‖p.formVector.val‖ ^ 2 = ∫ t in a..a+1, ‖p.F t‖ ^ 2 := by
  calc
    _ = ∫ x, ‖p.formVector.val x‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner _ _)]
      simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
    _ = ∫ x : Cell, ‖p.circleValue (x 0)‖ ^ 2 :=
      integral_congr_ae (p.formVector_value_ae.mono fun _ h =>
        congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
    _ = ∫ z : UnitAddCircle, ‖p.circleValue z‖ ^ 2 :=
      integral_comp_eval (μ := fun _ : Fin 3 => (volume : Measure UnitAddCircle)) (i := 0)
        (p.circleValue_continuous.norm.pow 2).aestronglyMeasurable
    _ = ∫ t in a..a+1, ‖p.circleValue (t : UnitAddCircle)‖ ^ 2 :=
      circle_integral_eq_interval _
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc a (a+1) := by
        simpa only [uIcc_of_le (by linarith : a ≤ a+1)] using ht
      change ‖p.circleValue (t : UnitAddCircle)‖^2 = ‖p.F t‖^2
      rw [p.circleValue_eval ht',norm_mul,gauge_norm,one_mul]

/-- Splits the axial circle coordinate from the two transverse coordinates. -/
def axialCellSplit : Cell ≃ᵐ UnitAddCircle × (Fin 2 → UnitAddCircle) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0

@[simp] theorem axialCellSplit_symm_zero (q : UnitAddCircle × (Fin 2 → UnitAddCircle)) :
    axialCellSplit.symm q 0 = q.1 := by simp [axialCellSplit]

/-- Haar average of the axial matrix entry over the transverse two-torus. -/
def transverseAxialAverage (A : Field) (z : UnitAddCircle) : ℝ :=
  ∫ y : Fin 2 → UnitAddCircle, A (axialCellSplit.symm (z,y)) 0 0

private theorem integrable_circleAxial_energy (A : Field) (hA : BoundedField A) :
    Integrable (fun x : Cell => A x 0 0*‖p.circleAxial (x 0)‖ ^ 2) := by
  obtain ⟨b,hb⟩ := hA.bound
  have hi := ((Lp.memLp (p.formVector.grad 0)).integrable_norm_pow
    (by decide : 2 ≠ 0)).bdd_mul (hA.measurable 0 0)
    ((hb 0 0).mono fun _ h => by simpa only [Real.norm_eq_abs] using h)
  exact hi.congr (p.formVector_axial_ae.mono fun _ h => by dsimp; rw [h])

private theorem weakForm_re_circle (A : Field) :
    (weakForm A p.formVector p.formVector).re =
      ∫ x : Cell, A x 0 0*‖p.circleAxial (x 0)‖ ^ 2 := by
  have hg : ∀ᵐ x ∂(volume : Measure Cell), ∀ j : Fin 3,
      p.formVector.grad j x = if j=0 then p.circleAxial (x 0) else 0 := by
    apply ae_all_iff.mpr
    intro j
    by_cases h : j = 0
    · subst j
      simpa only [↓reduceIte] using p.formVector_axial_ae
    · rw [p.formVector_transverse_zero j h]
      exact (Lp.coeFn_zero ℂ 2 (volume : Measure Cell)).mono fun x hx => by
        simpa only [h,↓reduceIte,Pi.zero_apply] using hx
  have hpoint : (fun x : Cell => pairing A x (fun i => p.formVector.grad i x)
      (fun i => p.formVector.grad i x)) =ᵐ[volume]
      fun x => ((A x 0 0*‖p.circleAxial (x 0)‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hg] with x hx
    simp only [pairing,hx]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
      · intro j _ hj
        simp [hj]
      · simp
    · intro i _ hi
      simp [hi]
    · simp
  unfold weakForm
  rw [integral_congr_ae hpoint,integral_complex_ofReal,Complex.ofReal_re]

/-- The actual full weak form of an axial trial is the physical derivative
energy with the transverse average of the axial conductivity. -/
theorem formVector_weakForm (A : Field) (hA : BoundedField A) :
    (weakForm A p.formVector p.formVector).re =
      ∫ t in a..a+1, transverseAxialAverage A (t : UnitAddCircle)*‖p.D t‖ ^ 2 := by
  let E (x : Cell) := A x 0 0*‖p.circleAxial (x 0)‖ ^ 2
  have hp : MeasurePreserving axialCellSplit.symm
      ((volume : Measure UnitAddCircle).prod (volume : Measure (Fin 2 → UnitAddCircle)))
      (volume : Measure Cell) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure UnitAddCircle))
      0).symm axialCellSplit
  have hE : Integrable E := p.integrable_circleAxial_energy A hA
  calc
    _ = ∫ x, E x := p.weakForm_re_circle A
    _ = ∫ z : UnitAddCircle, ∫ y : Fin 2 → UnitAddCircle, E (axialCellSplit.symm (z,y)) := by
      rw [← hp.integral_comp' E]
      exact integral_prod _ (hp.integrable_comp_of_integrable hE)
    _ = ∫ z : UnitAddCircle, transverseAxialAverage A z*‖p.circleAxial z‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [E,axialCellSplit_symm_zero,transverseAxialAverage,integral_mul_const]
    _ = ∫ t in a..a+1, transverseAxialAverage A (t : UnitAddCircle)*
        ‖p.circleAxial (t : UnitAddCircle)‖ ^ 2 :=
      circle_integral_eq_interval _
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc a (a+1) := by
        simpa only [uIcc_of_le (by linarith : a ≤ a+1)] using ht
      change transverseAxialAverage A (t : UnitAddCircle)*‖p.circleAxial (t : UnitAddCircle)‖^2 =
        transverseAxialAverage A (t : UnitAddCircle)*‖p.D t‖^2
      rw [p.circleAxial_eval ht',norm_mul,norm_neg,Complex.norm_I,norm_mul,gauge_norm,one_mul,one_mul]

/-- The interval integrand in the physical weak form is integrable. Only an
essential bound on the material entries is needed. -/
theorem intervalIntegrable_axial_energy (A : Field) (hA : BoundedField A) :
    IntervalIntegrable (fun t => transverseAxialAverage A (t : UnitAddCircle)*‖p.D t‖^2)
      volume a (a+1) := by
  let H (z : UnitAddCircle) := transverseAxialAverage A z*‖p.circleAxial z‖ ^ 2
  have hp : MeasurePreserving axialCellSplit.symm
      ((volume : Measure UnitAddCircle).prod (volume : Measure (Fin 2 → UnitAddCircle)))
      (volume : Measure Cell) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure UnitAddCircle))
      0).symm axialCellSplit
  have hi : Integrable H (volume : Measure UnitAddCircle) := by
    have h := (hp.integrable_comp_of_integrable (p.integrable_circleAxial_energy A hA)).integral_prod_left
    simpa only [H,Function.comp_def,axialCellSplit_symm_zero,transverseAxialAverage,
      integral_mul_const] using h
  have hf : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Ioc a (a+1))) (volume : Measure UnitAddCircle) := by
    change MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ioc a (a+1))) AddCircle.haarAddCircle
    simpa only [AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] using
      AddCircle.measurePreserving_mk (1 : ℝ) a
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : a ≤ a+1)]
  exact (hf.integrable_comp_of_integrable hi).congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change H (t : UnitAddCircle) = _
    have h := p.circleAxial_eval ⟨ht.1.le,ht.2⟩
    simp only [H,h,norm_mul,norm_neg,Complex.norm_I,gauge_norm,one_mul])

/-- A physical upper bound on the axial average gives the corresponding
weak-form estimate for every antiperiodic profile. -/
theorem formVector_weakForm_le (A : Field) (hA : BoundedField A) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a (a+1)))
    (havg : ∀ t ∈ Icc a (a+1), transverseAxialAverage A (t : UnitAddCircle) ≤ w t) :
    (weakForm A p.formVector p.formVector).re ≤ ∫ t in a..a+1, w t*‖p.D t‖^2 := by
  rw [p.formVector_weakForm A hA]
  have hab : a ≤ a+1 := by linarith
  exact intervalIntegral.integral_mono_on hab (p.intervalIntegrable_axial_energy A hA)
    ((hw.mul (p.continuousOn_D.norm.pow 2)).intervalIntegrable_of_Icc hab)
    (fun t ht => mul_le_mul_of_nonneg_right (havg t ht) (sq_nonneg _))

theorem chartGraph_value_ae :
    ∀ᵐ x ∂(volume : Measure Cell),
      formGraphValue 0 p.chartGraph x = p.circleValue (x 0) := by
  simpa only [chartGraph,formGraphValue_shift] using p.graph_value_ae

private theorem chart_value_injective : Injective (formGraphValue 0) := by
  intro v w h
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero
  rw [map_sub,h,sub_self]

/-- The graph assignment respects linear combinations of the physical
values on the cell. The derivative component is fixed by the Fourier graph. -/
theorem chartGraph_linear_combination {p q r : AntiperiodicProfile a} (c d : ℂ)
    (h : ∀ t ∈ Icc a (a+1), r.F t = c*p.F t+d*q.F t) :
    r.chartGraph = c • p.chartGraph+d • q.chartGraph := by
  apply chart_value_injective
  rw [map_add,map_smul,map_smul]
  apply Lp.ext
  let P := formGraphValue 0 p.chartGraph
  let Q := formGraphValue 0 q.chartGraph
  filter_upwards [p.chartGraph_value_ae,q.chartGraph_value_ae,r.chartGraph_value_ae,
    Lp.coeFn_add (c • P) (d • Q),Lp.coeFn_smul c P,Lp.coeFn_smul d Q]
      with x hp hq hr hab hcp hdq
  have hP : P x=p.circleValue (x 0) := hp
  have hQ : Q x=q.circleValue (x 0) := hq
  change _ = ((c • P)+(d • Q)) x
  rw [hr,hab,Pi.add_apply,hcp,hdq,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hP,hQ]
  let y := AddCircle.equivIoc (1 : ℝ) a (x 0)
  have hy : (y : ℝ) ∈ Icc a (a+1) := ⟨y.2.1.le,y.2.2⟩
  rw [← show ((y : ℝ) : UnitAddCircle) = x 0 from AddCircle.coe_equivIoc,
    r.circleValue_eval hy,p.circleValue_eval hy,q.circleValue_eval hy,h y hy]
  ring

/-- A family of profiles linear in its physical values defines a linear
trial map into the common form chart. -/
def linearChart {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (family : V → AntiperiodicProfile a)
    (hadd : ∀ v w t, t ∈ Icc a (a+1) →
      (family (v+w)).F t = (family v).F t+(family w).F t)
    (hsmul : ∀ (c : ℂ) v t, t ∈ Icc a (a+1) →
      (family (c • v)).F t = c*(family v).F t) : V →ₗ[ℂ] formGraph 0 where
  toFun v := (family v).chartGraph
  map_add' v w := by
    simpa only [one_smul] using chartGraph_linear_combination
      (p := family v) (q := family w) (r := family (v+w)) 1 1
      (fun t ht => by simpa only [one_mul] using hadd v w t ht)
  map_smul' c v := by
    simpa only [RingHom.id_apply,zero_smul,add_zero] using chartGraph_linear_combination
      (p := family v) (q := family v) (r := family (c • v)) c 0
      (fun t ht => by simpa only [zero_mul,add_zero] using hsmul c v t ht)

end AntiperiodicProfile

end PeriodicAcoustic
