import PeriodicAcoustic.Class540ExactResistances
import PeriodicAcoustic.WeightedDirichletResistance

/-! The periodic axial Rayleigh bound from reflection and the exact
one-dimensional resistance. -/

noncomputable section

open MeasureTheory Function Filter Set UnitAddTorus
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Class540

attribute [local instance] circleHaarMeasureSpace

private theorem integral_reflect_full {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) : (∫ t in (0:ℝ)..1, F (1-t)) = ∫ t in (0:ℝ)..1, F t := by
  simpa only [sub_self,sub_zero] using
    intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) F 1

private theorem integral_reflect_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) : (∫ t in (0:ℝ)..1/2, F (1-t)) = ∫ t in (1/2:ℝ)..1, F t := by
  simpa only [show (1:ℝ)-1/2=1/2 by norm_num,sub_zero] using
    intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1/2) F 1

private theorem integral_full_eq_two_mul_half (F : ℝ → ℝ) (hF : Continuous F)
    (hR : ∀ t, F (1-t)=F t) :
    (∫ t in (0:ℝ)..1, F t) = 2*(∫ t in (0:ℝ)..1/2, F t) := by
  have hhalf := integral_reflect_half F
  simp only [hR] at hhalf
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (0:ℝ) (1/2)) (hF.intervalIntegrable (1/2:ℝ) 1),← hhalf,two_mul]

private theorem reflection_parallelogram_integral (a : ℝ → ℝ) (F : ℝ → ℂ)
    (ha : Continuous a) (hF : Continuous F) (hR : ∀ t, a (1-t)=a t) :
    (∫ t in (0:ℝ)..1, a t*‖F t+F (1-t)‖^2) +
      (∫ t in (0:ℝ)..1, a t*‖F t-F (1-t)‖^2) =
        4*(∫ t in (0:ℝ)..1, a t*‖F t‖^2) := by
  let X (t : ℝ) := a t*‖F t+F (1-t)‖^2
  let Y (t : ℝ) := a t*‖F t-F (1-t)‖^2
  let Z (t : ℝ) := a t*‖F t‖^2
  have hFR : Continuous (fun t => F (1-t)) :=
    hF.comp (continuous_const.sub continuous_id)
  have hX : Continuous X := ha.mul ((hF.add hFR).norm.pow 2)
  have hY : Continuous Y := ha.mul ((hF.sub hFR).norm.pow 2)
  have hZ : Continuous Z := ha.mul (hF.norm.pow 2)
  have hZR : Continuous (fun t => Z (1-t)) :=
    hZ.comp (continuous_const.sub continuous_id)
  have hp (t : ℝ) : X t+Y t=2*(Z t+Z (1-t)) := by
    dsimp [X,Y,Z]
    rw [norm_add_sq_real,norm_sub_sq_real,hR]
    ring
  change (∫ t in (0:ℝ)..1, X t)+(∫ t in (0:ℝ)..1, Y t) = 4*(∫ t in (0:ℝ)..1, Z t)
  rw [← intervalIntegral.integral_add (hX.intervalIntegrable _ _) (hY.intervalIntegrable _ _)]
  simp_rw [hp]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hZ.intervalIntegrable _ _) (hZR.intervalIntegrable _ _),
    integral_reflect_full]
  ring

/-- The periodic axial gap at zero mean, obtained by splitting the
profile into its reflection-even and reflection-odd parts. -/
theorem lowerAxialConductivity_periodic_gap_of_odd {ε δ g : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hOddBound : ∀ (F D : ℝ → ℂ), Continuous D → (∀ t, HasDerivAt F (D t) t) →
      F 0 = 0 → F (1/2) = 0 → F 1 = 0 →
      g*(∫ t in (0:ℝ)..1, ‖F t‖^2) ≤ intervalWeightedEnergy (lowerAxialConductivity ε δ) D 0 1)
    (F D : ℝ → ℂ) (hD : Continuous D) (hder : ∀ t, HasDerivAt F (D t) t)
    (hends : F 0 = F 1) (hmean : (∫ t in (0:ℝ)..1, F t) = 0) :
    min g (Real.pi^2/4)*(∫ t in (0:ℝ)..1, ‖F t‖^2) ≤
      intervalWeightedEnergy (lowerAxialConductivity ε δ) D 0 1 := by
  let a := lowerAxialConductivity ε δ
  let Fe (t : ℝ) := F t+F (1-t)
  let Fo (t : ℝ) := F t-F (1-t)
  let De (t : ℝ) := D t-D (1-t)
  let Do (t : ℝ) := D t+D (1-t)
  let C := Real.pi^2/4
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hA : Continuous a := continuous_lowerAxialConductivity ε δ
  have hR (t : ℝ) : a (1-t)=a t := lowerAxialConductivity_reflect ε δ t
  have hDref : Continuous (fun t => D (1-t)) :=
    hD.comp (continuous_const.sub continuous_id)
  have hFref : Continuous (fun t => F (1-t)) :=
    hF.comp (continuous_const.sub continuous_id)
  have hDe : Continuous De := hD.sub hDref
  have hDo : Continuous Do := hD.add hDref
  have hFe : Continuous Fe := hF.add hFref
  have hFo : Continuous Fo := hF.sub hFref
  have hr (t : ℝ) : HasDerivAt (fun s : ℝ => F (1-s)) (-D (1-t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => 1-s) (-1) t := (hasDerivAt_id t).const_sub 1
    simpa only [Function.comp_def,neg_smul,one_smul] using (hder (1-t)).scomp t hlin
  have hde (t : ℝ) : HasDerivAt Fe (De t) t := by
    change HasDerivAt (F + fun s => F (1-s)) (D t-D (1-t)) t
    rw [sub_eq_add_neg]
    exact (hder t).add (hr t)
  have hdo (t : ℝ) : HasDerivAt Fo (Do t) t := by
    change HasDerivAt (F - fun s => F (1-s)) (D t+D (1-t)) t
    simpa only [sub_neg_eq_add] using (hder t).sub (hr t)
  have hmeanₑ : (∫ t in (0:ℝ)..1/2, Fe t) = 0 := by
    change (∫ t in (0:ℝ)..1/2, F t+F (1-t)) = 0
    rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hFref.intervalIntegrable _ _),
      integral_reflect_half,
      intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
        (hF.intervalIntegrable _ _),hmean]
  have haxial (t : ℝ) :
      ((1/2:ℝ)*Real.sin (Real.pi*((t-0)/(1/2-0))))^2 ≤ a t := by
    have h := cutAxialWeight_le_lowerAxialConductivity hε.le hδ t
    have he : ((1/2:ℝ)*Real.sin (Real.pi*((t-0)/(1/2-0))))^2 = halfCellCutWeight 0 t := by
      simp only [sub_zero,halfCellCutWeight,↓reduceIte]
      rw [show Real.pi*(t/(1/2)) = 2*Real.pi*t by ring]
      ring
    exact he.le.trans h
  have hEvenHalf : C*(∫ t in (0:ℝ)..1/2, ‖Fe t‖^2) ≤ ∫ t in (0:ℝ)..1/2, a t*‖De t‖^2 := by
    have h := sineSquared_poincare_interval Fe De hDe hde (by norm_num : (0:ℝ) < 1/2) hmeanₑ
    refine h.trans (intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ ?_)
    · exact (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul ((continuous_id.sub continuous_const).div_const _)))).pow 2
        |>.mul (hDe.norm.pow 2) |>.intervalIntegrable _ _
    · exact (hA.mul (hDe.norm.pow 2)).intervalIntegrable _ _
    · intro t _
      simpa only [sub_zero] using mul_le_mul_of_nonneg_right (haxial t) (sq_nonneg (‖De t‖))
  have hFeR (t : ℝ) : Fe (1-t)=Fe t := by simp only [Fe,sub_sub_cancel]; exact add_comm _ _
  have hDeR (t : ℝ) : De (1-t) = -De t := by simp only [De,sub_sub_cancel,neg_sub]
  have hEven : C*(∫ t in (0:ℝ)..1, ‖Fe t‖^2) ≤ ∫ t in (0:ℝ)..1, a t*‖De t‖^2 := by
    rw [integral_full_eq_two_mul_half (fun t => ‖Fe t‖^2) (hFe.norm.pow 2)
        (fun t => by rw [hFeR]),
      integral_full_eq_two_mul_half (fun t => a t*‖De t‖^2) (hA.mul (hDe.norm.pow 2))
        (fun t => by rw [hR,hDeR,norm_neg])]
    nlinarith only [hEvenHalf]
  have hF₀ : Fo 0 = 0 := by simp [Fo,hends]
  have hF₁ : Fo 1 = 0 := by simp [Fo,hends]
  have hFm : Fo (1/2) = 0 := by
    change F (1/2)-F (1-1/2) = 0
    rw [show (1:ℝ)-1/2=1/2 by norm_num,sub_self]
  have hOdd := hOddBound Fo Do hDo hdo hF₀ hFm hF₁
  have hEven' := (mul_le_mul_of_nonneg_right (min_le_right g C)
    (intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg (‖Fe t‖)))).trans hEven
  have hOdd' := (mul_le_mul_of_nonneg_right (min_le_left g C)
    (intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg (‖Fo t‖)))).trans hOdd
  have hMass :
      (∫ t in (0:ℝ)..1, ‖Fe t‖^2)+(∫ t in (0:ℝ)..1, ‖Fo t‖^2) =
        4*(∫ t in (0:ℝ)..1, ‖F t‖^2) := by
    simpa only [Fe,Fo,one_mul] using reflection_parallelogram_integral (fun _ => 1) F
      continuous_const hF (fun _ => rfl)
  have hEnergy :
      (∫ t in (0:ℝ)..1, a t*‖De t‖^2)+intervalWeightedEnergy a Do 0 1 =
        4*intervalWeightedEnergy a D 0 1 :=
    (add_comm _ _).trans (reflection_parallelogram_integral a D hA hD hR)
  have hsum := add_le_add hEven' hOdd'
  rw [← mul_add,hMass,hEnergy] at hsum
  nlinarith only [hsum]

/-- The full-period resistance gives a lower bound on the mean-zero
periodic axial form. -/
theorem lowerAxialConductivity_periodic_gap {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    (F D : ℝ → ℂ) (hD : Continuous D) (hder : ∀ t, HasDerivAt F (D t) t)
    (hends : F 0 = F 1) (hmean : (∫ t in (0:ℝ)..1, F t) = 0) :
    min (periodicLower ε δ) (Real.pi^2/4)*(∫ t in (0:ℝ)..1, ‖F t‖^2) ≤
      intervalWeightedEnergy (lowerAxialConductivity ε δ) D 0 1 := by
  refine lowerAxialConductivity_periodic_gap_of_odd hε hδ ?_ F D hD hder hends hmean
  intro Fo Do hDo hdo hF₀ hFm hF₁
  let a := lowerAxialConductivity ε δ
  have hA : Continuous a := continuous_lowerAxialConductivity ε δ
  have hpos (t : ℝ) : 0 < a t := lowerAxialConductivity_pos hε hδ t
  have hR (t : ℝ) : a (1-t)=a t := lowerAxialConductivity_reflect ε δ t
  have hI : 0 < periodicResistance ε δ := by
    change 0 < ((Real.sqrt ε)⁻¹+(Real.sqrt (ε+δ))⁻¹)/
      Real.sqrt (1+2*ε+2*Real.sqrt (ε*(ε+δ)))
    positivity
  have hOdd := intervalWeighted_two_half_circuits a Fo Do hA hpos hDo hdo
    (intervalResistance_half_circuits_eq a hR) hF₀ hFm hF₁
  have hIeq : intervalResistance a 0 1 = periodicResistance ε δ :=
    lowerAxialConductivity_resistance hε hδ hδ₁
  rw [hIeq] at hOdd
  unfold periodicLower
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hI).mpr (by simpa only [mul_comm] using hOdd)

private def periodicWeight (ε δ : ℝ) (i : Fin 3) (t : ℝ) : ℝ :=
  if i = 0 then lowerAxialConductivity ε δ t else Real.sin (Real.pi*t)^2

private theorem continuous_periodicWeight (ε δ : ℝ) (i : Fin 3) :
    Continuous (periodicWeight ε δ i) := by
  change Continuous (fun t => periodicWeight ε δ i t)
  by_cases h : i = 0
  · simpa only [periodicWeight,h,↓reduceIte] using continuous_lowerAxialConductivity ε δ
  · simp only [periodicWeight,h,↓reduceIte]
    fun_prop

private theorem periodicWeight_bounds {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (i : Fin 3) (t : ℝ) :
    0 ≤ periodicWeight ε δ i t ∧ periodicWeight ε δ i t ≤ ε+1+δ := by
  have hS := Real.sin_sq_le_one (Real.pi*t)
  have hC := Real.cos_sq_le_one (Real.pi*t)
  by_cases h : i = 0
  · simp only [periodicWeight,h,↓reduceIte]
    refine ⟨(lowerAxialConductivity_pos hε hδ t).le,?_⟩
    have hnonneg : 0 ≤ Real.cos (Real.pi*t)^2+δ*Real.sin (Real.pi*t)^2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hδ (sq_nonneg _))
    have hprod := mul_le_mul_of_nonneg_right hS hnonneg
    have hδS := mul_le_mul_of_nonneg_left hS hδ
    unfold lowerAxialConductivity
    linarith only [hprod,hδS,hC]
  · simp only [periodicWeight,h,↓reduceIte]
    exact ⟨sq_nonneg _,by linarith only [hS,hε,hδ]⟩

private theorem periodicLower_pos_of_params {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    0 < periodicLower ε δ := by
  change 0 < 16/(((Real.sqrt ε)⁻¹+(Real.sqrt (ε+δ))⁻¹)/
    Real.sqrt (1+2*ε+2*Real.sqrt (ε*(ε+δ))))
  positivity

/-- A periodic mean-zero estimate for the one-dimensional axial form. -/
def AxialPeriodicLowerBound (ε δ g : ℝ) : Prop :=
  ∀ (F D : ℝ → ℂ), Continuous D → (∀ t, HasDerivAt F (D t) t) → F 0 = F 1 →
    (∫ t in (0:ℝ)..1, F t) = 0 →
    g*(∫ t in (0:ℝ)..1, ‖F t‖^2) ≤ intervalWeightedEnergy (lowerAxialConductivity ε δ) D 0 1

theorem axialPeriodicLowerBound_of_resistance {ε δ g : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hgap : g ≤ min (periodicLower ε δ) (Real.pi^2/4)) :
    AxialPeriodicLowerBound ε δ g := by
  intro F D hD hDer hEnds hMean
  have h := lowerAxialConductivity_periodic_gap hε hδ hδ₁ F D hD hDer hEnds hMean
  exact (mul_le_mul_of_nonneg_right hgap
    (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))).trans h

/-- Tensorization transfers the axial estimate and the transverse
first gap to smooth profiles on the cube. -/
theorem periodicCubeProfile_poincare_of_axial_gap {ε δ g : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hg : 0 ≤ g) (hGC : g ≤ Real.pi^2/4) (hAxial : AxialPeriodicLowerBound ε δ g)
    (F : Phase → ℂ) (D : Fin 3 → Phase → ℂ) (hF : Measurable F)
    (hD : ∀ i, Continuous (D i))
    (hDer : ∀ i x t, HasDerivAt (fun s => F (update x i s)) (D i (update x i t)) t)
    (hEnds : ∀ x, F (update x (0 : Fin 3) 0)=F (update x (0 : Fin 3) 1))
    {M N : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) (hN : ∀ i x, ‖D i x‖ ≤ N) :
    g*meanVariance wholeCellProbability F ≤
      ∑ i, ∫ x, periodicWeight ε δ i (x i)*‖D i x‖^2 ∂wholeCellProbability := by
  let μ (_ : Fin 3) := intervalProbability 0 1
  let ρ := Measure.pi μ
  let E (i : Fin 3) (x : Phase) := periodicWeight ε δ i (x i)*‖D i x‖^2
  let _ : IsProbabilityMeasure (intervalProbability 0 1) :=
    intervalProbability_isProbability zero_lt_one
  let _ : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure wholeCellProbability)
  have hEmeas (i : Fin 3) : Measurable (E i) :=
    ((continuous_periodicWeight ε δ i).comp (continuous_apply i)).measurable.mul
      ((hD i).measurable.norm.pow_const 2)
  have hEbound (i : Fin 3) (x : Phase) : ‖E i x‖ ≤ (ε+1+δ)*N^2 := by
    have hW := periodicWeight_bounds hε hδ i (x i)
    change ‖periodicWeight ε δ i (x i)*‖D i x‖^2‖ ≤ (ε+1+δ)*N^2
    rw [Real.norm_of_nonneg (mul_nonneg hW.1 (sq_nonneg _))]
    exact mul_le_mul hW.2 (pow_le_pow_left₀ (norm_nonneg _) (hN i x) 2)
      (sq_nonneg _) (by linarith only [hε,hδ])
  have hEint (i : Fin 3) : Integrable (E i) ρ :=
    Integrable.of_bound (hEmeas i).aestronglyMeasurable _ (Eventually.of_forall (hEbound i))
  have hS (i : Fin 3) (x : Phase) :
      g*coordinateVariance μ F i x ≤ ∫ t, E i (update x i t) ∂μ i := by
    let f (t : ℝ) := F (update x i t)
    let d (t : ℝ) := D i (update x i t)
    let c := ∫ t in (0:ℝ)..1, f t
    have hd : Continuous d := (hD i).comp (continuous_const.update i continuous_id)
    have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hDer i x t).continuousAt
    have hc : (∫ t in (0:ℝ)..1, f t-c) = 0 := by
      rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const]
      simp only [sub_zero,one_smul,c,sub_self]
    have hconvert :
        g*(∫ t in (0:ℝ)..1, ‖f t-c‖^2) ≤ ∫ t in (0:ℝ)..1, periodicWeight ε δ i t*‖d t‖^2 := by
      by_cases hi : i = 0
      · subst i
        have h := hAxial (fun t => f t-c) d hd
          (fun t => (hDer 0 x t).sub_const c) (by rw [show f 0=f 1 from hEnds x]) hc
        simpa only [periodicWeight,↓reduceIte,intervalWeightedEnergy] using h
      · have h := sineSquared_poincare_variance_interval f d hd (hDer i x)
          (by norm_num : (0:ℝ) < 1)
        have hC : (Real.pi^2/4)*(∫ t in (0:ℝ)..1, ‖f t-c‖^2) ≤
            ∫ t in (0:ℝ)..1, periodicWeight ε δ i t*‖d t‖^2 := by
          simpa only [periodicWeight,hi,↓reduceIte,sub_zero,inv_one,one_smul,one_mul,div_one,c] using h
        exact (mul_le_mul_of_nonneg_right hGC
          (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))).trans hC
    simpa only [coordinateVariance,meanVariance,μ,integral_intervalProbability zero_lt_one,
      sub_zero,inv_one,one_smul,E,update_self,f,d,c] using hconvert
  have hI (i : Fin 3) :
      g*(∫ x, coordinateVariance μ F i x ∂ρ) ≤ ∫ x, E i x ∂ρ := by
    have hm : Measurable (fun z : Phase × ℝ => E i (update z.1 i z.2)) :=
      (hEmeas i).comp measurable_update'
    have hi : Integrable (fun x => ∫ t, E i (update x i t) ∂μ i) ρ := by
      apply Integrable.of_bound hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        ((ε+1+δ)*N^2)
      exact Eventually.of_forall fun x => by
        simpa only [probReal_univ,mul_one] using
          norm_integral_le_of_norm_le_const (μ := μ i)
            (Eventually.of_forall fun t => hEbound i (update x i t))
    have h := integral_mono_of_nonneg
      (Eventually.of_forall (fun x => mul_nonneg hg
        (integral_nonneg (fun _ => sq_nonneg _) : 0 ≤ coordinateVariance μ F i x)))
      hi (Eventually.of_forall (hS i))
    rw [integral_const_mul,integral_coordinateAverage_eq μ i (E i) (hEint i)] at h
    exact h
  change g*meanVariance ρ F ≤ ∑ i, ∫ x, E i x ∂ρ
  apply (mul_le_mul_of_nonneg_left (meanVariance_pi_le μ F hF hM) hg).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hI i

theorem periodicCubeProfile_poincare_of_gap {ε δ g : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hg : 0 ≤ g)
    (hgap : g ≤ min (periodicLower ε δ) (Real.pi^2/4))
    (F : Phase → ℂ) (D : Fin 3 → Phase → ℂ) (hF : Measurable F)
    (hD : ∀ i, Continuous (D i))
    (hDer : ∀ i x t, HasDerivAt (fun s => F (update x i s)) (D i (update x i t)) t)
    (hEnds : ∀ x, F (update x (0 : Fin 3) 0)=F (update x (0 : Fin 3) 1))
    {M N : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) (hN : ∀ i x, ‖D i x‖ ≤ N) :
    g*meanVariance wholeCellProbability F ≤
      ∑ i, ∫ x, periodicWeight ε δ i (x i)*‖D i x‖^2 ∂wholeCellProbability :=
  periodicCubeProfile_poincare_of_axial_gap hε hδ hg (hgap.trans (min_le_right _ _))
    (axialPeriodicLowerBound_of_resistance hε hδ hδ₁ hgap) F D hF hD hDer hEnds hM hN

theorem periodicCubeProfile_poincare {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25)
    (F : Phase → ℂ) (D : Fin 3 → Phase → ℂ) (hF : Measurable F)
    (hD : ∀ i, Continuous (D i))
    (hDer : ∀ i x t, HasDerivAt (fun s => F (update x i s)) (D i (update x i t)) t)
    (hEnds : ∀ x, F (update x (0 : Fin 3) 0)=F (update x (0 : Fin 3) 1))
    {M N : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) (hN : ∀ i x, ‖D i x‖ ≤ N) :
    periodicLower ε δ*meanVariance wholeCellProbability F ≤
      ∑ i, ∫ x, periodicWeight ε δ i (x i)*‖D i x‖^2 ∂wholeCellProbability :=
  periodicCubeProfile_poincare_of_gap hε hδ (by nlinarith only [hεup,hδup])
    (periodicLower_pos_of_params hε hδ).le
    (le_min le_rfl (periodicLower_lt_cutoff hε hεup hδ hδup).le)
    F D hF hD hDer hEnds hM hN

private theorem lowerComparisonWeight_eq (ε δ : ℝ) (x : Cell) (i : Fin 3) :
    lowerComparisonWeight ε δ x i = periodicWeight ε δ i (cubeRepresentative x i) := by
  by_cases h : i = 0
  · subst i
    rfl
  · simp [lowerComparisonWeight,periodicWeight,h]

private theorem measurable_lowerComparisonWeight (ε δ : ℝ) (i : Fin 3) :
    Measurable (fun x => lowerComparisonWeight ε δ x i) := by
  simp_rw [lowerComparisonWeight_eq]
  exact (continuous_periodicWeight ε δ i).measurable.comp ((measurable_pi_apply i).comp
    (measurable_subtype_coe.comp (measurableEquivPiIoc (0 : Phase)).measurable))

theorem lowerComparisonField_bounded {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    BoundedField (lowerComparisonField ε δ) := by
  constructor
  · intro i j
    by_cases h : i = j
    · simpa only [lowerComparisonField,h,↓reduceIte] using
        (measurable_lowerComparisonWeight ε δ i).aestronglyMeasurable
    · simp only [lowerComparisonField,h,↓reduceIte]
      exact aestronglyMeasurable_const
  · refine ⟨ε+1+δ,fun i j => Eventually.of_forall fun x => ?_⟩
    by_cases h : i = j
    · subst j
      have hb := periodicWeight_bounds hε hδ i (cubeRepresentative x i)
      simpa only [lowerComparisonField,↓reduceIte,lowerComparisonWeight_eq,abs_of_nonneg hb.1] using hb.2
    · simp only [lowerComparisonField,h,↓reduceIte,abs_zero]
      positivity

private theorem integrable_lowerComparisonEnergy {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (i : Fin 3) (v : CellL2) :
    Integrable (fun x => lowerComparisonWeight ε δ x i*‖v x‖^2) := by
  apply ((Lp.memLp v).integrable_norm_pow (by decide : 2 ≠ 0)).bdd_mul
    (measurable_lowerComparisonWeight ε δ i).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    have hw := periodicWeight_bounds hε hδ i (cubeRepresentative x i)
    simpa only [lowerComparisonWeight_eq,Real.norm_of_nonneg hw.1] using hw.2

private theorem lowerComparisonField_weakForm_re {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    {k : Phase} (u : FormVector k) :
    (weakForm (lowerComparisonField ε δ) u u).re =
      ∑ i, ∫ x, lowerComparisonWeight ε δ x i*‖u.grad i x‖^2 := by
  let E (i : Fin 3) (x : Cell) := lowerComparisonWeight ε δ x i*‖u.grad i x‖^2
  have hpoint (x : Cell) : pairing (lowerComparisonField ε δ) x
      (fun i => u.grad i x) (fun i => u.grad i x) = ∑ i, (E i x : ℂ) := by
    unfold pairing
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [E,lowerComparisonField,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
    · intro j _ hj
      simp [lowerComparisonField,Ne.symm hj]
    · simp
  simp_rw [weakForm,hpoint]
  rw [integral_finsetSum _ (fun i _ => (integrable_lowerComparisonEnergy hε hδ i (u.grad i)).ofReal)]
  simp only [integral_complex_ofReal,Complex.re_sum,Complex.ofReal_re]
  rfl

private theorem integral_wholeCell_torus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Cell → E) (hF : AEStronglyMeasurable F (volume : Measure Cell)) :
    (∫ x, F (torusProjection x) ∂wholeCellProbability) = ∫ x, F x := by
  let hp := torusProjection_preserves_wholeCell
  have hm : AEStronglyMeasurable F (Measure.map torusProjection wholeCellProbability) :=
    hp.map_eq.symm ▸ hF
  calc
    _ = ∫ x, F x ∂Measure.map torusProjection wholeCellProbability :=
      (integral_map hp.measurable.aemeasurable hm).symm
    _ = _ := by rw [hp.map_eq]

private theorem cubeRepresentative_projection_whole_ae :
    (fun x => cubeRepresentative (torusProjection x)) =ᵐ[wholeCellProbability] id := by
  rw [wholeCellProbability_eq_restrict]
  have hs : MeasurableSet {x : Phase | ∀ i, x i ∈ Ioc (0 : ℝ) 1} :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  filter_upwards [ae_restrict_mem hs] with x hx
  let y : {z : Phase // ∀ i, z i ∈ Ioc ((0 : Phase) i) ((0 : Phase) i+1)} :=
    ⟨x, fun i => by simpa only [Pi.zero_apply,zero_add] using hx i⟩
  exact congrArg Subtype.val ((measurableEquivPiIoc (0 : Phase)).apply_symm_apply y)

private theorem periodicCubePolynomial_endpoints (S : Finset Index) (c : Index → ℂ)
    (i : Fin 3) (x : Phase) :
    physicalCubePolynomial 0 S c (update x i 0) = physicalCubePolynomial 0 S c (update x i 1) := by
  have hp : torusProjection (update x i 0) = torusProjection (update x i 1) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [torusProjection,update_self,AddCircle.coe_zero,AddCircle.coe_period]
    · simp only [torusProjection,update_of_ne h]
  have hzero (y : Phase) : blochGauge (-(0 : Phase)) y = 1 := by simp [blochGauge,blochDot]
  simp only [physicalCubePolynomial,blochGauge_neg_momentum,hzero,one_mul,hp]

private theorem physicalCubePolynomial_zeroPhase_ae (S : Finset Index) (c : Index → ℂ) :
    physicalCubePolynomial 0 S c =ᵐ[wholeCellProbability]
      fun x => fourierPolynomial S c (torusProjection x) := by
  have h := physicalCubeRestriction_polynomial_ae 0 S c
  exact h.symm.trans ((physicalCubeRestriction_ae 0 _).mono fun _ hx => by
    simpa only [neg_zero,blochGaugeValue,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
      neg_zero,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul] using hx)

private theorem periodicLower_truncate {ε δ g : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hg : 0 ≤ g) (hGC : g ≤ Real.pi^2/4)
    (hAxial : AxialPeriodicLowerBound ε δ g) (u : FormVector 0) (S : Finset Index) :
    let v := truncateFormVector 0 S u
    g*(‖v.val‖^2-‖mFourierCoeff v.val 0‖^2) ≤
      (weakForm (lowerComparisonField ε δ) v v).re := by
  let v := truncateFormVector 0 S u
  let F := physicalCubePolynomial 0 S (mFourierCoeff u.val)
  let D (i : Fin 3) (x : Phase) :=
    Complex.I*physicalCubePolynomial 0 S (mFourierCoeff (u.grad i)) x
  have hF : Measurable F := (physicalCubePolynomial_continuous 0 S _).measurable
  have hD (i : Fin 3) : Continuous (D i) :=
    continuous_const.mul (physicalCubePolynomial_continuous 0 S _)
  have hd (i : Fin 3) (x : Phase) (t : ℝ) :
      HasDerivAt (fun s => F (update x i s)) (D i (update x i t)) t := by
    have h := physicalCubePolynomial_coordinate_derivative 0 S (mFourierCoeff u.val) i x t
    have hgrad : mFourierCoeff (u.grad i) =
        (fun n => (momentum 0 n i : ℂ)*mFourierCoeff u.val n) := funext (u.grad_coeff i)
    simpa only [D,F,hgrad] using h
  have hM := physicalCubePolynomial_norm_le 0 S (mFourierCoeff u.val)
  have hN (i : Fin 3) (x : Phase) : ‖D i x‖ ≤ ∑ j, ∑ n ∈ S, ‖mFourierCoeff (u.grad j) n‖ := by
    have h := physicalCubePolynomial_norm_le 0 S (mFourierCoeff (u.grad i)) x
    rw [show ‖D i x‖ = ‖physicalCubePolynomial 0 S (mFourierCoeff (u.grad i)) x‖ by simp [D]]
    exact h.trans (Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg (fun n _ => norm_nonneg (mFourierCoeff (u.grad j) n)))
      (Finset.mem_univ i))
  have ht := periodicCubeProfile_poincare_of_axial_gap hε hδ hg hGC hAxial F D hF hD hd
    (periodicCubePolynomial_endpoints S (mFourierCoeff u.val) 0) hM hN
  have hFae : F =ᵐ[wholeCellProbability] fun x => v.val (torusProjection x) :=
    physicalCubePolynomial_zeroPhase_ae S _
  have hmass : (∫ x, ‖F x‖^2 ∂wholeCellProbability) = ‖v.val‖^2 := by
    calc
      _ = ∫ x, ‖v.val (torusProjection x)‖^2 ∂wholeCellProbability :=
        integral_congr_ae (hFae.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
      _ = ∫ x, ‖v.val x‖^2 := integral_wholeCell_torus _
        ((Lp.memLp v.val).integrable_norm_pow (by decide : 2 ≠ 0)).aestronglyMeasurable
      _ = _ := (AxialResistance.norm_sq_physical v.val).symm
  have hmean : (∫ x, F x ∂wholeCellProbability) = mFourierCoeff v.val 0 := by
    rw [integral_congr_ae hFae,integral_wholeCell_torus _ (Lp.aestronglyMeasurable v.val)]
    simp [mFourierCoeff,mFourier_zero]
  have hE (i : Fin 3) :
      (∫ x, periodicWeight ε δ i (x i)*‖D i x‖^2 ∂wholeCellProbability) =
        ∫ x, lowerComparisonWeight ε δ x i*‖v.grad i x‖^2 := by
    let g := v.grad i
    have hg : physicalCubePolynomial 0 S (mFourierCoeff (u.grad i)) =ᵐ[wholeCellProbability]
        fun x => g (torusProjection x) := physicalCubePolynomial_zeroPhase_ae S _
    rw [← integral_wholeCell_torus _
      (integrable_lowerComparisonEnergy hε hδ i g).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hg,cubeRepresentative_projection_whole_ae] with x hx hr
    dsimp only [id] at hr
    simp only [D,hx,norm_mul,Complex.norm_I,one_mul,lowerComparisonWeight_eq,hr]
  rw [meanVariance_eq_secondMoment_sub hF hM,hmass,hmean] at ht
  simp_rw [hE] at ht
  rw [← lowerComparisonField_weakForm_re hε hδ] at ht
  exact ht

/-- The periodic weak fibre estimate with subtraction of the constant mode. -/
theorem periodicLower_weakForm_of_axial_gap {ε δ g : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hg : 0 ≤ g) (hGC : g ≤ Real.pi^2/4)
    (hAxial : AxialPeriodicLowerBound ε δ g) (u : FormVector 0) :
    g*(‖u.val‖^2-‖mFourierCoeff u.val 0‖^2) ≤
      (weakForm (lowerComparisonField ε δ) u u).re := by
  have hv := tendsto_truncate_val 0 u
  have hm := ((coefficientCLM 0).continuous.continuousAt.tendsto.comp hv).norm.pow 2
  have hl := ((hv.norm.pow 2).sub hm).const_mul g
  have hr := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_weakForm_truncateBoth (lowerComparisonField ε δ) (lowerComparisonField_bounded hε hδ) 0 u u)
  simp only [Function.comp_def,coefficientCLM_apply] at hl
  exact le_of_tendsto_of_tendsto hl hr
    (Eventually.of_forall fun S => periodicLower_truncate hε hδ hg hGC hAxial u S)

theorem periodicLower_weakForm_of_gap {ε δ g : ℝ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hg : 0 ≤ g)
    (hgap : g ≤ min (periodicLower ε δ) (Real.pi^2/4)) (u : FormVector 0) :
    g*(‖u.val‖^2-‖mFourierCoeff u.val 0‖^2) ≤
      (weakForm (lowerComparisonField ε δ) u u).re :=
  periodicLower_weakForm_of_axial_gap hε hδ hg (hgap.trans (min_le_right _ _))
    (axialPeriodicLowerBound_of_resistance hε hδ hδ₁ hgap) u

theorem periodicLower_weakForm {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25) (u : FormVector 0) :
    periodicLower ε δ*(‖u.val‖^2-‖mFourierCoeff u.val 0‖^2) ≤
      (weakForm (lowerComparisonField ε δ) u u).re :=
  periodicLower_weakForm_of_gap hε hδ (by nlinarith only [hεup,hδup])
    (periodicLower_pos_of_params hε hδ).le
    (le_min le_rfl (periodicLower_lt_cutoff hε hεup hδ hδup).le) u

/-- The periodic comparison required for Class 540 follows from the
literal material lower form, for any weak-fibre vector of mean zero. -/
theorem periodicLower_of_material_of_axial_gap (A : Field) (hA : BoundedField A)
    {ε δ g : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hg : 0 ≤ g) (hGC : g ≤ Real.pi^2/4)
    (hAxial : AxialPeriodicLowerBound ε δ g)
    (hcmp : RealElliptic (affineField A (lowerComparisonField ε δ) (-1)) 0)
    (u : FormVector 0) (hu : mFourierCoeff u.val 0 = 0) :
    g*‖u.val‖^2 ≤ (weakForm A u u).re := by
  let B := lowerComparisonField ε δ
  have hB : BoundedField B := lowerComparisonField_bounded hε hδ
  have hp := periodicLower_weakForm_of_axial_gap hε hδ hg hGC hAxial u
  simp only [hu,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at hp
  have h := weakForm_floor (affineField_bounded A B hA hB (-1)) hcmp u
  rw [affineField_weakForm A B hA hB] at h
  simp only [zero_mul,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,
    Complex.add_re,Complex.neg_re] at h
  exact hp.trans (by change (weakForm B u u).re ≤ (weakForm A u u).re; linarith only [h])

theorem periodicLower_of_material_of_gap (A : Field) (hA : BoundedField A)
    {ε δ g : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hg : 0 ≤ g)
    (hgap : g ≤ min (periodicLower ε δ) (Real.pi^2/4))
    (hcmp : RealElliptic (affineField A (lowerComparisonField ε δ) (-1)) 0)
    (u : FormVector 0) (hu : mFourierCoeff u.val 0 = 0) :
    g*‖u.val‖^2 ≤ (weakForm A u u).re :=
  periodicLower_of_material_of_axial_gap A hA hε hδ hg (hgap.trans (min_le_right _ _))
    (axialPeriodicLowerBound_of_resistance hε hδ hδ₁ hgap) hcmp u hu

theorem periodicLower_of_material (A : Field) (hA : BoundedField A)
    {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25)
    (hcmp : RealElliptic (affineField A (lowerComparisonField ε δ) (-1)) 0)
    (u : FormVector 0) (hu : mFourierCoeff u.val 0 = 0) :
    periodicLower ε δ*‖u.val‖^2 ≤ (weakForm A u u).re :=
  periodicLower_of_material_of_gap A hA hε hδ (by nlinarith only [hεup,hδup])
    (periodicLower_pos_of_params hε hδ).le
    (le_min le_rfl (periodicLower_lt_cutoff hε hεup hδ hδup).le) hcmp u hu

end PeriodicAcoustic.Class540
