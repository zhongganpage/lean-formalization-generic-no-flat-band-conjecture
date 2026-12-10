import PeriodicAcoustic.Class50ParityAllocation
import PeriodicAcoustic.Class50FirstTransverseGap
import PeriodicAcoustic.Class50AxialParityGraph
import PeriodicAcoustic.Class50TiltedReference
import PeriodicAcoustic.Class39OpticalFixedPotential
import PeriodicAcoustic.Class43ShiftedSectors

/-! The first-harmonic Young charges summed over the complete physical
Fourier lattice. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class50

open Class49

attribute [local instance] circleHaarMeasureSpace

private def chargeDown (n : ℤ) : ℝ :=
  if n % 2 = 0 then firstHarmonicEvenAllocation n (n-1) else firstHarmonicOddCharge (n-1) n

private def chargeUp (n : ℤ) : ℝ :=
  if n % 2 = 0 then firstHarmonicEvenAllocation n (n+1) else firstHarmonicOddCharge (n+1) n

private theorem evenAllocation_bounds (e o : ℤ) :
    4/25 ≤ firstHarmonicEvenAllocation e o ∧ firstHarmonicEvenAllocation e o ≤ 1 := by
  unfold firstHarmonicEvenAllocation
  split_ifs <;> norm_num

private theorem oddCharge_bounds (e o : ℤ) : 0 ≤ firstHarmonicOddCharge e o ∧ firstHarmonicOddCharge e o ≤ 1 := by
  by_cases he : e = 0
  · simp [firstHarmonicOddCharge,he]
  rw [firstHarmonicOddCharge,ite_eq_right he]
  have hp : 0 < 16*firstHarmonicEvenAllocation e o :=
    mul_pos (by norm_num) (firstHarmonicEvenAllocation_pos e o)
  refine ⟨(one_div_pos.mpr hp).le,(div_le_iff₀ hp).mpr ?_⟩
  linarith only [(evenAllocation_bounds e o).1]

private theorem chargeDown_bounds (n : ℤ) : 0 ≤ chargeDown n ∧ chargeDown n ≤ 1 := by
  unfold chargeDown
  split
  · exact ⟨(firstHarmonicEvenAllocation_pos _ _).le,(evenAllocation_bounds _ _).2⟩
  · exact oddCharge_bounds _ _

private theorem chargeUp_bounds (n : ℤ) : 0 ≤ chargeUp n ∧ chargeUp n ≤ 1 := by
  unfold chargeUp
  split
  · exact ⟨(firstHarmonicEvenAllocation_pos _ _).le,(evenAllocation_bounds _ _).2⟩
  · exact oddCharge_bounds _ _

private theorem young_edge_mass (e o : ℤ) (he : e ≠ 0) (a b : ℂ) :
    ‖a‖*‖b‖/2 ≤ firstHarmonicEvenAllocation e o*‖a‖^2 + firstHarmonicOddCharge e o*‖b‖^2 := by
  let g := firstHarmonicEvenAllocation e o
  have hg : 0 < g := firstHarmonicEvenAllocation_pos e o
  have h16 : 0 < 16*g := by positivity
  have hs := sq_nonneg (4*g*‖a‖-‖b‖)
  rw [firstHarmonicOddCharge,ite_eq_right he]
  have h := (le_div_iff₀ h16).mpr
    (show (‖a‖*‖b‖/2-g*‖a‖^2)*(16*g) ≤ ‖b‖^2 by nlinarith only [hs])
  rw [show ‖b‖^2/(16*g) = (1/(16*g))*‖b‖^2 by ring] at h
  linarith only [h]

private theorem step_mass_bound {f : CellL2} (hf : ZeroAxialMean f)
    {r : Index} (hr : r 0 = 1) (n : Index) :
    ‖mFourierCoeff f n‖*‖mFourierCoeff f (n-r)‖/2 ≤
      chargeDown (n 0)*‖mFourierCoeff f n‖^2 + chargeUp ((n-r) 0)*‖mFourierCoeff f (n-r)‖^2 := by
  have hPrev : (n-r) 0 = n 0-1 := by simp only [Pi.sub_apply,hr]
  by_cases hn : n 0 % 2 = 0
  · have hp : (n-r) 0 % 2 ≠ 0 := by rw [hPrev]; omega
    by_cases hz : n 0 = 0
    · simp only [hf n hz,norm_zero,zero_mul,zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add]
      exact mul_nonneg (chargeUp_bounds _).1 (sq_nonneg _)
    simpa only [hPrev,chargeDown,chargeUp,ite_eq_left hn,
      ite_eq_right (show (n 0-1) % 2 ≠ 0 by rwa [hPrev] at hp),sub_add_cancel] using
        young_edge_mass (n 0) (n 0-1) hz (mFourierCoeff f n) (mFourierCoeff f (n-r))
  · have hp : (n-r) 0 % 2 = 0 := by rw [hPrev]; omega
    by_cases hz : (n-r) 0 = 0
    · simp only [hf (n-r) hz,norm_zero,mul_zero,zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
      exact mul_nonneg (chargeDown_bounds _).1 (sq_nonneg _)
    have h := young_edge_mass ((n-r) 0) (n 0) hz (mFourierCoeff f (n-r)) (mFourierCoeff f n)
    rw [hPrev] at hp
    simp only [chargeDown,chargeUp,ite_eq_right hn,ite_eq_left hp,hPrev,sub_add_cancel]
    rw [hPrev] at h
    linarith only [h,mul_comm ‖mFourierCoeff f n‖ ‖mFourierCoeff f (n-r)‖]

/-- The retained odd weighted Fourier mass after the first-harmonic charges. -/
def firstHarmonicRetainedMass (f : CellL2) (n : Index) : ℝ :=
  if n 0 % 2 = 1 then firstHarmonicOddRemainder (n 0)*‖mFourierCoeff f n‖^2 else 0

private theorem retainedMass_identity (f : CellL2) (n : Index) :
    firstHarmonicRetainedMass f n =
      (3/5)*‖mFourierCoeff f n‖^2 - chargeDown (n 0)*‖mFourierCoeff f n‖^2 -
        chargeUp (n 0)*‖mFourierCoeff f n‖^2 := by
  by_cases he : n 0 % 2 = 0
  · have ho : n 0 % 2 ≠ 1 := by omega
    simp only [firstHarmonicRetainedMass,ite_eq_right ho,chargeDown,chargeUp,ite_eq_left he]
    have h := firstHarmonicEvenAllocation_sum (n 0)
    linear_combination ‖mFourierCoeff f n‖^2*h
  · have ho : n 0 % 2 = 1 := by omega
    simp only [firstHarmonicRetainedMass,ite_eq_left ho,chargeDown,chargeUp,ite_eq_right he,
      firstHarmonicOddRemainder]
    ring

private theorem chargeMass_summable (f : CellL2) {w : ℤ → ℝ}
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) :
    Summable (fun n : Index => w (n 0)*‖mFourierCoeff f n‖^2) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hw _).1 (sq_nonneg _)) (fun n => ?_)
    (Transverse.sq_sum f).summable
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw (n 0)).2 (sq_nonneg ‖mFourierCoeff f n‖)

/-- The retained Fourier mass is summable for every physical (L²) value. -/
theorem firstHarmonicRetainedMass_summable (f : CellL2) : Summable (firstHarmonicRetainedMass f) := by
  change Summable (fun n => firstHarmonicRetainedMass f n)
  simp_rw [retainedMass_identity]
  exact (((Transverse.sq_sum f).summable.mul_left (3/5:ℝ)).sub
    (chargeMass_summable f chargeDown_bounds)).sub (chargeMass_summable f chargeUp_bounds)

/-- Each axial unit shift spends the same prescribed Young budget,
regardless of its transverse shift. The bound is on the complete
physical character expectation. -/
theorem firstHarmonic_character_budget (f : CellL2) (hf : ZeroAxialMean f) (r : Index)
    (hr : r 0 = 1) :
    ‖inner ℂ f (characterL2Mul r f)‖/2 + (∑' n, firstHarmonicRetainedMass f n) ≤ (3/5)*‖f‖^2 := by
  let c := mFourierCoeff f
  let down (n : Index) := chargeDown (n 0)*‖c n‖^2
  let up (n : Index) := chargeUp (n 0)*‖c n‖^2
  let edge (n : Index) := conj (c n)*c (n-r)
  have hd : Summable down := chargeMass_summable f chargeDown_bounds
  have hu : Summable up := chargeMass_summable f chargeUp_bounds
  have hShift : HasSum (fun n => up (n-r)) (∑' n, up n) := by
    simp only [sub_eq_add_neg]
    exact (Equiv.addRight (-r)).hasSum_iff.mpr hu.hasSum
  have hPair : HasSum edge (inner ℂ f (characterL2Mul r f)) := by
    simpa only [edge,c,characterL2Mul_coeff,L2.inner_def,RCLike.inner_apply'] using
      hasSum_prod_mFourierCoeff f (characterL2Mul r f)
  have hEdge (n : Index) : ‖edge n‖/2 ≤ down n+up (n-r) := by
    simpa only [edge,c,down,up,norm_mul,Complex.norm_conj] using step_mass_bound hf hr n
  have hNorm : Summable (fun n => ‖edge n‖/2) :=
    Summable.of_nonneg_of_le (fun _ => div_nonneg (norm_nonneg _) (by norm_num)) hEdge
      (hd.add hShift.summable)
  have hNorm' : Summable (fun n => ‖edge n‖) := by
    have heq : (fun n => (2:ℝ)*(‖edge n‖/2)) = fun n => ‖edge n‖ := funext (fun n => by ring)
    exact heq ▸ hNorm.mul_left (2:ℝ)
  have h₁ : ‖inner ℂ f (characterL2Mul r f)‖/2 ≤ ∑' n, ‖edge n‖/2 := by
    rw [← hPair.tsum_eq,tsum_div_const]
    exact div_le_div_of_nonneg_right (norm_tsum_le_tsum_norm hNorm') (by norm_num)
  have h₂ := hNorm.tsum_le_tsum hEdge (hd.add hShift.summable)
  rw [hd.tsum_add hShift.summable,hShift.tsum_eq] at h₂
  have hMass : (∑' n, firstHarmonicRetainedMass f n) =
      (3/5)*‖f‖^2 - (∑' n, down n) - (∑' n, up n) := by
    simp_rw [retainedMass_identity]
    have hq := (Transverse.sq_sum f).summable.mul_left (3/5:ℝ)
    rw [(hq.sub hd).tsum_sub hu,hq.tsum_sub hd,tsum_mul_left,(Transverse.sq_sum f).tsum_eq]
  linarith only [h₁,h₂,hMass]

/-- The two first harmonics share the budget in the proportions (3/5)
and (2/5). This leaves the same retained mass as the scalar allocation. -/
theorem firstHarmonic_combined_character_budget (f : CellL2) (hf : ZeroAxialMean f) :
    (∑' n, firstHarmonicRetainedMass f n) ≤ (3/5)*‖f‖^2 +
      (3/10)*(inner ℂ f (characterL2Mul (g 1 1 0) f)).re +
      (1/5)*(inner ℂ f (characterL2Mul (g 1 1 1) f)).im := by
  have hr := firstHarmonic_character_budget f hf (g 1 1 0) rfl
  have hi := firstHarmonic_character_budget f hf (g 1 1 1) rfl
  have hr₀ := (abs_le.mp (Complex.abs_re_le_norm (inner ℂ f (characterL2Mul (g 1 1 0) f)))).1
  have hi₀ := (abs_le.mp (Complex.abs_im_le_norm (inner ℂ f (characterL2Mul (g 1 1 1) f)))).1
  linarith only [hr,hi,hr₀,hi₀]

private def stationaryWeight (r : Index) (x : Cell) : ℝ := 1-cosine r x

private theorem stationaryWeight_nonneg (r : Index) (x : Cell) : 0 ≤ stationaryWeight r x := by
  apply sub_nonneg.mpr
  exact (Complex.re_le_norm _).trans (((mFourier r).norm_coe_le_norm x).trans_eq mFourier_norm)

private theorem sqrtWeight_continuous (r : Index) : Continuous (fun x => Real.sqrt (stationaryWeight r x)) :=
  (continuous_const.sub (Complex.continuous_re.comp (mFourier r).continuous)).sqrt

private def sqrtWeightMul (r : Index) : CellL2 →L[ℂ] CellL2 :=
  Class43.axialProfileMultiplier _ (sqrtWeight_continuous r)

private theorem sqrtWeight_transverse {r : Index} (hr : r 0 = 0) :
    TransverseFunction (fun x => Real.sqrt (stationaryWeight r x)) := by
  intro x y hxy
  have htr : Class43.transversePoint x = Class43.transversePoint y := by
    funext j
    exact hxy _ (Fin.succ_ne_zero j)
  have hpad : Class35.padTransverseFrequency (fun j => r j.succ) = r := by
    funext j
    refine Fin.cases hr.symm (fun _ => rfl) j
  have hc : mFourier r x = mFourier r y := by
    rw [← hpad,Class35.mFourier_padTransverseFrequency,Class35.mFourier_padTransverseFrequency,htr]
  exact congrArg (fun z : ℂ => Real.sqrt (1-z.re)) hc

private theorem sqrtWeight_commutes {r : Index} (hr : r 0 = 0) (m : ℤ) (f : CellL2) :
    axialL2Projection m (sqrtWeightMul r f) = sqrtWeightMul r (axialL2Projection m f) :=
  Class39.transversePotential_commutes_axial _ (continuous_boundedPotential (sqrtWeight_continuous r))
    (sqrtWeight_transverse hr) m f

private theorem sqrtWeight_norm_sq_ae (r : Index) (f : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), ‖sqrtWeightMul r f x‖^2 = stationaryWeight r x*‖f x‖^2 := by
  have h := potentialOperator_ae _ (continuous_boundedPotential (sqrtWeight_continuous r)) f
  filter_upwards [h] with x hx
  change sqrtWeightMul r f x = (Real.sqrt (stationaryWeight r x) : ℂ)*f x at hx
  rw [hx,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (stationaryWeight_nonneg r x)]

private theorem sqrtWeight_norm_sq (r : Index) (f : CellL2) :
    ‖sqrtWeightMul r f‖^2 = ∫ x, stationaryWeight r x*‖f x‖^2 :=
  ((mass_eq_norm _).symm.trans (mass_fourierCoeff _)).trans
    (integral_congr_ae (sqrtWeight_norm_sq_ae r f))

private theorem weight_integrable (r : Index) (f : CellL2) :
    Integrable (fun x => stationaryWeight r x*‖f x‖^2) :=
  ((Lp.memLp (sqrtWeightMul r f)).integrable_norm_pow (by decide : 2 ≠ 0)).congr
    (sqrtWeight_norm_sq_ae r f)

private theorem sine_inner (f : CellL2) (r : Index) :
    (inner ℂ f (characterL2Mul r f)).im = ∫ x, sine r x*‖f x‖^2 := by
  change RCLike.im (∫ x, inner ℂ (f x) (characterL2Mul r f x)) = _
  rw [← integral_im (L2.integrable_inner f (characterL2Mul r f))]
  apply integral_congr_ae
  filter_upwards [characterL2Mul_ae r f] with x hx
  change (inner ℂ (f x) (characterL2Mul r f x)).im = _
  rw [hx,← smul_eq_mul,inner_smul_right]
  simp [sine,Complex.mul_im,← Complex.ofReal_pow]

private theorem sine_integrable (r : Index) (f : CellL2) :
    Integrable (fun x => sine r x*‖f x‖^2) := by
  apply ((Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)).bdd_mul (c := 1)
  · exact (Complex.continuous_im.comp (mFourier r).continuous).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    exact (Complex.abs_im_le_norm _).trans (((mFourier r).norm_coe_le_norm x).trans_eq mFourier_norm)

private theorem sqrtWeight_gradient_coeff {r : Index} (hr : r 0 = 0)
    (u : FormVector sidePhase) (n : Index) :
    mFourierCoeff (sqrtWeightMul r (u.grad 0)) n =
      ((2*Real.pi*(n 0 : ℝ) : ℝ) : ℂ)*mFourierCoeff (sqrtWeightMul r u.val) n := by
  have h := Class43.axialFormProjection_first_gradient (n 0) u
  simp only [Class43.axialFormProjection_gradient,Class43.axialFormProjection_value,
    show sidePhase 0 = 0 from rfl,add_zero] at h
  calc
    _ = mFourierCoeff (axialL2Projection (n 0) (sqrtWeightMul r (u.grad 0))) n := by
      simp [axialL2Projection_coeff]
    _ = _ := by
      rw [sqrtWeight_commutes hr,h,map_smul,← sqrtWeight_commutes hr]
      rw [← coefficientCLM_apply n (_ • _),map_smul,coefficientCLM_apply,axialL2Projection_coeff]
      simp [smul_eq_mul]

private theorem sqrtWeight_parityOdd_coeff {r : Index} (hr : r 0 = 0)
    (u : formGraph sidePhase) (n : Index) :
    mFourierCoeff (sqrtWeightMul r (formGraphValue sidePhase (axialParityOdd sidePhase u))) n =
      if n 0 % 2 = 1 then mFourierCoeff (sqrtWeightMul r (formGraphValue sidePhase u)) n else 0 := by
  rw [axialParityGraph_value,axialParityL2_commutes_of_axial _ _ (sqrtWeight_commutes hr),axialParityL2_coeff]

private theorem retained_h_bound {r : Index} (hr : r 0 = 0) (u : formGraph sidePhase) :
    Real.pi^2*(403/220)*‖sqrtWeightMul r (formGraphValue sidePhase (axialParityOdd sidePhase u))‖^2 ≤
      ∑' n, firstHarmonicRetainedMass (sqrtWeightMul r (formGraphGrad sidePhase 0 u)) n := by
  change _ ≤ ∑' n, firstHarmonicRetainedMass (sqrtWeightMul r ((formGraphEquiv sidePhase u).grad 0)) n
  rw [← (Transverse.sq_sum (sqrtWeightMul r (formGraphValue sidePhase (axialParityOdd sidePhase u)))).tsum_eq,
    ← tsum_mul_left]
  refine ((Transverse.sq_sum _).summable.mul_left _).tsum_le_tsum
    ?_ (firstHarmonicRetainedMass_summable _)
  intro n
  rw [sqrtWeight_parityOdd_coeff hr,firstHarmonicRetainedMass]
  by_cases ho : n 0 % 2 = 1
  · rw [ite_eq_left ho,ite_eq_left ho,sqrtWeight_gradient_coeff hr]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [one_mul,mul_one,mul_zero,add_zero,zero_div,mul_pow] using
      firstHarmonic_oddPotential_le (n 0) ho (h := 1) (H := 0) zero_le_one le_rfl
  · simp only [ite_eq_right ho,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,le_refl]

private theorem retained_H_bound {r : Index} (hr : r 0 = 0) (u : formGraph sidePhase) :
    Real.pi^2*(1/5)*‖sqrtWeightMul r (formGraphValue sidePhase (axialParityOdd sidePhase u))‖^2 ≤
      (1/20)*‖sqrtWeightMul r (formGraphGrad sidePhase 0 u)‖^2 := by
  change _ ≤ (1/20)*‖sqrtWeightMul r ((formGraphEquiv sidePhase u).grad 0)‖^2
  rw [← (Transverse.sq_sum (sqrtWeightMul r (formGraphValue sidePhase (axialParityOdd sidePhase u)))).tsum_eq,
    ← (Transverse.sq_sum (sqrtWeightMul r ((formGraphEquiv sidePhase u).grad 0))).tsum_eq,
    ← tsum_mul_left,← tsum_mul_left]
  apply Summable.tsum_le_tsum _ ((Transverse.sq_sum _).summable.mul_left _)
  · exact (Transverse.sq_sum _).summable.mul_left _
  intro n
  rw [sqrtWeight_parityOdd_coeff hr]
  by_cases ho : n 0 % 2 = 1
  · rw [ite_eq_left ho,sqrtWeight_gradient_coeff hr]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [one_mul,mul_zero,zero_mul,zero_add,mul_pow] using
      firstHarmonic_oddPotential_le (n 0) ho (h := 0) (H := 1) le_rfl zero_le_one
  · simp only [ite_eq_right ho,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    positivity

/-- The full physical axial form leaves the strong reference untouched
and retains the Class 50 potential on the odd part of the state. -/
theorem physical_axial_lower_with_oddPotential (u : formGraph sidePhase) :
    (∫ x, alpha2 x*‖formGraphGrad sidePhase 0 u x‖^2) +
      Real.pi^2*(∫ x, oddRetainedPotential x*‖formGraphValue sidePhase (axialParityOdd sidePhase u) x‖^2) ≤
    ∫ x, alpha x*‖formGraphGrad sidePhase 0 u x‖^2 := by
  let v := formGraphGrad sidePhase 0 u
  let f := sqrtWeightMul (g 0 1 0) v
  let w := sqrtWeightMul (g 0 1 1) v
  let odd := formGraphValue sidePhase (axialParityOdd sidePhase u)
  have hf : ZeroAxialMean f := by
    intro n hn
    change mFourierCoeff (sqrtWeightMul (g 0 1 0) ((formGraphEquiv sidePhase u).grad 0)) n = 0
    rw [sqrtWeight_gradient_coeff rfl,hn]
    simp
  have hh := retained_h_bound (r := g 0 1 0) rfl u
  have hH := retained_H_bound (r := g 0 1 1) rfl u
  have hC := firstHarmonic_combined_character_budget f hf
  let A (x : Cell) := alpha2 x*‖v x‖^2
  let B (x : Cell) := (3/5:ℝ)*‖f x‖^2
  let C (x : Cell) := (1/20:ℝ)*‖w x‖^2
  let D (x : Cell) := (3/10:ℝ)*(cosine (g 1 1 0) x*‖f x‖^2)
  let F (x : Cell) := (1/5:ℝ)*(sine (g 1 1 1) x*‖f x‖^2)
  have hA : Integrable A := alpha2_integrable v
  have hB : Integrable B := ((Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul _
  have hD : Integrable D := (Transverse.cos_integrable _ _).const_mul _
  have hF : Integrable F := (sine_integrable _ _).const_mul _
  have hC' : Integrable C := ((Lp.memLp w).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul _
  have hActual : (∫ x, alpha x*‖v x‖^2) = (∫ x,A x) +
      (3/5)*‖f‖^2 + (1/20)*‖w‖^2 +
      (3/10)*(inner ℂ f (characterL2Mul (g 1 1 0) f)).re +
      (1/5)*(inner ℂ f (characterL2Mul (g 1 1 1) f)).im := by
    calc
      _ = ∫ x, A x+B x+C x+D x+F x := by
        apply integral_congr_ae
        filter_upwards [sqrtWeight_norm_sq_ae (g 0 1 0) v,sqrtWeight_norm_sq_ae (g 0 1 1) v] with x hx hy
        change ‖f x‖^2 = stationaryWeight (g 0 1 0) x*‖v x‖^2 at hx
        change ‖w x‖^2 = stationaryWeight (g 0 1 1) x*‖v x‖^2 at hy
        simp only [A,B,C,D,F,hx,hy,stationaryWeight,alpha,alpha2]
        ring
      _ = _ := by
        have hOuter : (∫ x, A x+B x+C x+D x+F x) = (∫ x, A x+B x+C x+D x)+(∫ x,F x) :=
          integral_add (((hA.add hB).add hC').add hD) hF
        have hFour : (∫ x, A x+B x+C x+D x) = (∫ x, A x+B x+C x)+(∫ x,D x) :=
          integral_add ((hA.add hB).add hC') hD
        have hThree : (∫ x, A x+B x+C x) = (∫ x, A x+B x)+(∫ x,C x) :=
          integral_add (hA.add hB) hC'
        have hTwo : (∫ x, A x+B x) = (∫ x,A x)+(∫ x,B x) := integral_add hA hB
        rw [hOuter,hFour,hThree,hTwo]
        simp only [B,C,D,F,integral_const_mul,Transverse.char_inner,sine_inner]
        rw [(mass_fourierCoeff f).symm.trans (mass_eq_norm f),
          (mass_fourierCoeff w).symm.trans (mass_eq_norm w)]
  have hPot : (∫ x, oddRetainedPotential x*‖odd x‖^2) =
      (403/220)*‖sqrtWeightMul (g 0 1 0) odd‖^2+(1/5)*‖sqrtWeightMul (g 0 1 1) odd‖^2 := by
    rw [sqrtWeight_norm_sq,sqrtWeight_norm_sq,← integral_const_mul,← integral_const_mul,
      ← integral_add ((weight_integrable (g 0 1 0) odd).const_mul _)
        ((weight_integrable (g 0 1 1) odd).const_mul _)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by simp only [oddRetainedPotential,stationaryWeight]; ring)
  change (∫ x,A x) + Real.pi^2*(∫ x, oddRetainedPotential x*‖odd x‖^2) ≤ ∫ x, alpha x*‖v x‖^2
  rw [hPot,hActual]
  change Real.pi^2*(403/220)*‖sqrtWeightMul (g 0 1 0) odd‖^2 ≤
    ∑' n, firstHarmonicRetainedMass f n at hh
  change Real.pi^2*(1/5)*‖sqrtWeightMul (g 0 1 1) odd‖^2 ≤ (1/20)*‖w‖^2 at hH
  linarith only [hh,hH,hC]

set_option maxHeartbeats 650000 in
/-- Physical allocation in the form used by the Class 50 comparison. -/
theorem firstHarmonic_oddPotential_physical (u : FormVector sidePhase) :
    Real.pi^2*(∫ x, oddRetainedPotential x*‖axialParityL2 1 u.val x‖^2) ≤
      (∫ x, alpha x*‖u.grad 0 x‖^2) - (∫ x, alpha2 x*‖u.grad 0 x‖^2) := by
  have h := physical_axial_lower_with_oddPotential ((formGraphEquiv sidePhase).symm u)
  rw [axialParityGraph_value] at h
  change (∫ x, alpha2 x*‖u.grad 0 x‖^2) +
    Real.pi^2*(∫ x, oddRetainedPotential x*‖axialParityL2 1 u.val x‖^2) ≤
      ∫ x, alpha x*‖u.grad 0 x‖^2 at h
  linarith only [h]

end PeriodicAcoustic.Class50
