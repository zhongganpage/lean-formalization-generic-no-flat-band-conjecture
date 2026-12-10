import PeriodicAcoustic.InertiaBracket
import PeriodicAcoustic.PeriodicRayleighGap
import PeriodicAcoustic.CornerFreeShells
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exact comparisons of the closed resistance expressions in Class 540.
The last step is a form-level version of the two-phase min–max argument. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class540

attribute [local instance] circleHaarMeasureSpace

/-- The coefficient in the transverse-average upper comparison. -/
def upperCoefficient : ℝ := 11/12

def alpha (ε δ : ℝ) : ℝ := ε+δ

private def periodicDenominator (ε δ : ℝ) : ℝ :=
  Real.sqrt (1+2*ε+2*Real.sqrt (ε*alpha ε δ))

/-- The closed expression for the resistance of the periodic comparison. -/
def periodicResistance (ε δ : ℝ) : ℝ :=
  ((Real.sqrt ε)⁻¹+(Real.sqrt (alpha ε δ))⁻¹)/periodicDenominator ε δ

/-- The reciprocal of the short-cell trial resistance `R`. -/
def trialConductance (ε δ : ℝ) : ℝ :=
  Real.sqrt (alpha ε δ * (upperCoefficient+alpha ε δ))

def trialResistance (ε δ : ℝ) : ℝ := (trialConductance ε δ)⁻¹

/-- The trial mass lower bound at cutoff width `η=10⁻³`. -/
def trialNormBound (ε δ : ℝ) : ℝ :=
  (1-2*(1/1000 : ℝ))*
    (1-Real.sqrt 2*trialConductance ε δ/(4*upperCoefficient*(1/1000 : ℝ)))^2

def periodicLower (ε δ : ℝ) : ℝ := 16/periodicResistance ε δ

def antiperiodicUpper (ε δ : ℝ) : ℝ := 8*trialConductance ε δ/trialNormBound ε δ

theorem antiperiodicUpper_eq_resistance (ε δ : ℝ) :
    antiperiodicUpper ε δ = 8/(trialResistance ε δ * trialNormBound ε δ) := by
  simp only [antiperiodicUpper,trialResistance,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

private theorem alpha_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) : 0 < alpha ε δ :=
  add_pos_of_pos_of_nonneg hε hδ

private theorem alpha_le {ε δ : ℝ} (hδ : δ ≤ 4*ε/25) : alpha ε δ ≤ (29/25)*ε := by
  unfold alpha
  linarith

private theorem alpha_small {ε δ : ℝ} (hε : ε ≤ 1/(10:ℝ)^12) (hδ : δ ≤ 4*ε/25) :
    alpha ε δ ≤ (29/25)/(10:ℝ)^12 := by
  calc
    _ ≤ (29/25)*ε := alpha_le hδ
    _ ≤ (29/25)*(1/(10:ℝ)^12) := mul_le_mul_of_nonneg_left hε (by norm_num)
    _ = _ := by ring

private theorem periodicDenominator_ge_one {ε δ : ℝ} (hε : 0 < ε) : 1 ≤ periodicDenominator ε δ := by
  unfold periodicDenominator
  have h : (1 : ℝ) ≤ 1+2*ε+2*Real.sqrt (ε*alpha ε δ) := by
    linarith only [hε,Real.sqrt_nonneg (ε*alpha ε δ)]
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h

private theorem periodicResistance_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    0 < periodicResistance ε δ := by
  unfold periodicResistance
  exact div_pos (add_pos (inv_pos.mpr (Real.sqrt_pos.mpr hε))
    (inv_pos.mpr (Real.sqrt_pos.mpr (alpha_pos hε hδ))))
    (zero_lt_one.trans_le (periodicDenominator_ge_one hε))

private theorem trialConductance_pos {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    0 < trialConductance ε δ := by
  have hα := alpha_pos hε hδ
  unfold trialConductance upperCoefficient
  positivity

theorem trialConductance_lt {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25) :
    trialConductance ε δ < 104/(10:ℝ)^8 := by
  have hα := alpha_pos hε hδ
  have hb := alpha_small hεup hδup
  have hu : 0 ≤ upperCoefficient+alpha ε δ := by unfold upperCoefficient; positivity
  have hp : alpha ε δ * (upperCoefficient+alpha ε δ) < (104/(10:ℝ)^8)^2 := calc
    _ ≤ ((29/25)/(10:ℝ)^12)*(upperCoefficient+(29/25)/(10:ℝ)^12) :=
      mul_le_mul hb (add_le_add_right hb _) hu (by positivity)
    _ < _ := by norm_num [upperCoefficient]
  exact (Real.sqrt_lt_sqrt (mul_nonneg hα.le hu) hp).trans_eq (Real.sqrt_sq (by positivity))

theorem trialNormBound_gt {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25) :
    (997/1000 : ℝ) < trialNormBound ε δ := by
  have hR := trialConductance_lt hε hεup hδ hδup
  have hs : Real.sqrt 2 < (3/2 : ℝ) :=
    (Real.sqrt_lt_sqrt (by norm_num) (show (2 : ℝ) < (3/2 : ℝ)^2 by norm_num)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hfrac : Real.sqrt 2*trialConductance ε δ/(4*upperCoefficient*(1/1000:ℝ)) < 1/2000 := by
    apply (div_lt_iff₀ (by norm_num [upperCoefficient])).mpr
    calc
      _ ≤ (3/2 : ℝ)*trialConductance ε δ :=
        mul_le_mul_of_nonneg_right hs.le (trialConductance_pos hε hδ).le
      _ < (3/2 : ℝ)*(104/(10:ℝ)^8) := mul_lt_mul_of_pos_left hR (by norm_num)
      _ < _ := by norm_num [upperCoefficient]
  have hsq : (1-1/2000 : ℝ)^2 <
      (1-Real.sqrt 2*trialConductance ε δ/(4*upperCoefficient*(1/1000:ℝ)))^2 := by
    apply (sq_lt_sq₀ (by norm_num) (by linarith)).mpr
    linarith
  calc
    _ < (1-2*(1/1000 : ℝ))*(1-1/2000)^2 := by norm_num
    _ < _ := mul_lt_mul_of_pos_left hsq (by norm_num)

/-- The ratio of the two closed resistances simplifies before any numeric
estimates are used. -/
theorem periodic_trial_resistance_ratio {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    periodicResistance ε δ * trialConductance ε δ / 2 =
      Real.sqrt (upperCoefficient+alpha ε δ) * (1+Real.sqrt (alpha ε δ/ε)) /
        (2*periodicDenominator ε δ) := by
  have hα := alpha_pos hε hδ
  have hden : 0 < periodicDenominator ε δ := zero_lt_one.trans_le (periodicDenominator_ge_one hε)
  unfold periodicResistance trialConductance
  rw [Real.sqrt_mul hα.le,Real.sqrt_div hα.le]
  field_simp [(Real.sqrt_pos.mpr hε).ne',(Real.sqrt_pos.mpr hα).ne',hden.ne']
  ring

theorem periodic_trial_resistance_ratio_lt {ε δ : ℝ} (hε : 0 < ε)
    (hεup : ε ≤ 1/(10:ℝ)^12) (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25) :
    periodicResistance ε δ * trialConductance ε δ / 2 < 996/1000 := by
  have hα := alpha_pos hε hδ
  have hupperS : Real.sqrt (upperCoefficient+alpha ε δ) < 958/1000 := by
    have hp : upperCoefficient+alpha ε δ < (958/1000 : ℝ)^2 :=
      (add_le_add_right (alpha_small hεup hδup) upperCoefficient).trans_lt
        (by norm_num [upperCoefficient])
    exact (Real.sqrt_lt_sqrt (by unfold upperCoefficient; positivity) hp).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hratioS : Real.sqrt (alpha ε δ/ε) < 1078/1000 := by
    have hp : alpha ε δ/ε < (1078/1000 : ℝ)^2 := by
      exact (div_le_iff₀ hε).mpr (alpha_le hδup) |>.trans_lt (by norm_num)
    exact (Real.sqrt_lt_sqrt (by positivity) hp).trans_eq (Real.sqrt_sq (by norm_num))
  have hden := periodicDenominator_ge_one (δ := δ) hε
  rw [periodic_trial_resistance_ratio hε hδ]
  apply (div_lt_iff₀ (by positivity : 0 < 2*periodicDenominator ε δ)).mpr
  calc
    _ ≤ (958/1000 : ℝ)*(1+1078/1000) :=
      mul_le_mul hupperS.le (add_le_add_right hratioS.le _) (by positivity) (by norm_num)
    _ < (996/1000 : ℝ)*2 := by norm_num
    _ ≤ _ := by nlinarith only [hden]

private theorem periodicDenominator_lt_two {ε δ : ℝ} (hε : 0 < ε)
    (hεup : ε ≤ 1/(10:ℝ)^12) (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25) :
    periodicDenominator ε δ < 2 := by
  have hα := alpha_pos hε hδ
  have hsmall : Real.sqrt (ε*alpha ε δ) < 2/(10:ℝ)^12 := by
    have hp : ε*alpha ε δ < (2/(10:ℝ)^12)^2 :=
      (mul_le_mul hεup (alpha_small hεup hδup) hα.le (by positivity)).trans_lt (by norm_num)
    exact (Real.sqrt_lt_sqrt (by positivity) hp).trans_eq (Real.sqrt_sq (by positivity))
  unfold periodicDenominator
  have hp : 1+2*ε+2*Real.sqrt (ε*alpha ε δ) < (2 : ℝ)^2 := by linarith only [hεup,hsmall]
  exact (Real.sqrt_lt_sqrt (by positivity) hp).trans_eq (Real.sqrt_sq (by norm_num))

theorem periodicLower_lt_cutoff {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25) :
    periodicLower ε δ < Real.pi^2/4 := by
  have hα := alpha_pos hε hδ
  have hs : Real.sqrt ε ≤ 1/(10:ℝ)^6 :=
    (Real.sqrt_le_sqrt (show ε ≤ (1/(10:ℝ)^6)^2 by norm_num at hεup ⊢; exact hεup)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hi : (10:ℝ)^6 ≤ (Real.sqrt ε)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hε)).mpr (by nlinarith only [hs])
  have hd : 0 < periodicDenominator ε δ := zero_lt_one.trans_le (periodicDenominator_ge_one hε)
  have hI : 16 < periodicResistance ε δ := by
    unfold periodicResistance
    apply (lt_div_iff₀ hd).mpr
    linarith only [hi,periodicDenominator_lt_two hε hεup hδ hδup,
      inv_nonneg.mpr (Real.sqrt_nonneg (alpha ε δ))]
  have hπ : (1 : ℝ) < Real.pi^2/4 := by nlinarith [Real.pi_gt_three]
  exact ((div_lt_one ((by norm_num : (0 : ℝ) < 16).trans hI)).mpr hI).trans hπ

/-- The trial upper threshold and the periodic lower threshold are
strictly separated below the cut energy. -/
theorem resistance_thresholds_separate {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25) :
    0 < antiperiodicUpper ε δ ∧
      antiperiodicUpper ε δ < periodicLower ε δ ∧ periodicLower ε δ < Real.pi^2/4 := by
  have hI := periodicResistance_pos hε hδ
  have hN := trialNormBound_gt hε hεup hδ hδup
  have hNp : 0 < trialNormBound ε δ := (by norm_num : (0 : ℝ) < 997/1000).trans hN
  have hR := trialConductance_pos hε hδ
  refine ⟨div_pos (mul_pos (by norm_num) hR) hNp,?_,periodicLower_lt_cutoff hε hεup hδ hδup⟩
  apply (div_lt_div_iff₀ hNp hI).mpr
  have h := periodic_trial_resistance_ratio_lt hε hεup hδ hδup
  nlinarith only [h,hN]

private theorem antiperiodic_zero_omitted (A : Field) (hA : BoundedField A)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) : ¬ Present A (halfPeriodPhase 1) 0 := by
  apply zero_omitted_of_nontrivial_phase ha hA hell
  rintro ⟨n,hn⟩
  have h := hn 0
  change 2*Real.pi*(n 0 : ℝ)+Real.pi = 0 at h
  have ht : Real.pi*(2*(n 0 : ℝ)+1) = 0 := by linear_combination h
  have hz : 2*(n 0 : ℝ)+1 = 0 := (mul_eq_zero.mp ht).resolve_left Real.pi_ne_zero
  have hz' : 2*n 0+1 = 0 := by exact_mod_cast hz
  omega

private theorem pencil_energy (A : Field) (hA : BoundedField A)
    (k : Phase) (E : ℝ) (u : formGraph 0) :
    (inner ℂ u (formPencil A hA E k u)).re =
      (weakForm A (fibreChart k u) (fibreChart k u)).re - E*‖(fibreChart k u).val‖^2 := by
  rw [inner_formPencil_physical,← chart_apply,← chart_value k u]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← RCLike.re_eq_complex_re,← norm_sq_eq_re_inner]

/-- Disjointness of the two specified phase spectra on the comparison window. The
antiperiodic trials and observations encode the two-dimensional spectral
count. This statement assumes the three form comparisons, which must be
constructed from the material hypotheses in the source. -/
theorem comparison_phases_disjoint_of_separated_thresholds (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {g U : ℝ} (hsep : U < g)
    (J : (Fin 2 → ℂ) →ₗ[ℂ] formGraph 0) (O : formGraph 0 →ₗ[ℂ] (Fin 2 → ℂ))
    (hJ : Function.Injective J)
    (hperiodic : ∀ u : FormVector 0, mFourierCoeff u.val 0 = 0 →
      g * ‖u.val‖^2 ≤ (weakForm A u u).re)
    (htrial : ∀ z : Fin 2 → ℂ, let u := fibreChart (halfPeriodPhase 1) (J z)
      (weakForm A u u).re ≤ U * ‖u.val‖^2)
    (hcomplement : ∀ g : formGraph 0, O g = 0 → let u := fibreChart (halfPeriodPhase 1) g
      (Real.pi^2/4)*‖u.val‖^2 ≤ (weakForm A u u).re) :
    ∀ E ∈ Ico 0 (Real.pi^2/4), ¬ (Present A 0 E ∧ Present A (halfPeriodPhase 1) E) := by
  let k := halfPeriodPhase 1
  intro E hE
  by_cases hz : E = 0
  · subst E
    exact fun h => antiperiodic_zero_omitted A hA ha hell h.2
  by_cases hlow : E < g
  · intro hp
    obtain ⟨u,hu,hm,hw⟩ := periodic_present_mem_rayleighSet hz hp.1
    have hmass : 0 < ‖u.val‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hquot := (le_div_iff₀ hmass).mpr (hperiodic u hm)
    exact (not_le_of_gt hlow) (hquot.trans_eq hw)
  · have hnonzero (u : formGraph 0) (hu : u ≠ 0) : (fibreChart k u).val ≠ 0 :=
      fun hz => hu (formGraph_zero_of_value_zero 0 u (by simpa only [chart_value] using hz))
    suffices homit : ¬ Present A k E by exact fun h => homit h.2
    refine Inertia.omitted_of_comparisons A hA hsym k E E J O ?_ ?_ E ⟨le_rfl,le_rfl⟩
    · intro z hz
      have hJz : J z ≠ 0 := fun hzero => hz (hJ (hzero.trans J.map_zero.symm))
      have hmass : 0 < ‖(fibreChart k (J z)).val‖^2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (hnonzero _ hJz))
      rw [pencil_energy]
      exact sub_neg.mpr ((htrial z).trans_lt
        (mul_lt_mul_of_pos_right (hsep.trans_le (le_of_not_gt hlow)) hmass))
    · intro u hu hOu
      have hmass : 0 < ‖(fibreChart k u).val‖^2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (hnonzero _ hu))
      rw [pencil_energy]
      exact sub_pos.mpr ((mul_lt_mul_of_pos_right hE.2 hmass).trans_le (hcomplement u hOu))

theorem comparison_phases_disjoint_of_form_comparisons (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25)
    (J : (Fin 2 → ℂ) →ₗ[ℂ] formGraph 0) (O : formGraph 0 →ₗ[ℂ] (Fin 2 → ℂ))
    (hJ : Function.Injective J)
    (hperiodic : ∀ u : FormVector 0, mFourierCoeff u.val 0 = 0 →
      periodicLower ε δ * ‖u.val‖^2 ≤ (weakForm A u u).re)
    (htrial : ∀ z : Fin 2 → ℂ, let u := fibreChart (halfPeriodPhase 1) (J z)
      (weakForm A u u).re ≤ antiperiodicUpper ε δ * ‖u.val‖^2)
    (hcomplement : ∀ g : formGraph 0, O g = 0 → let u := fibreChart (halfPeriodPhase 1) g
      (Real.pi^2/4)*‖u.val‖^2 ≤ (weakForm A u u).re) :
    ∀ E ∈ Ico 0 (Real.pi^2/4), ¬ (Present A 0 E ∧ Present A (halfPeriodPhase 1) E) :=
  comparison_phases_disjoint_of_separated_thresholds A hA hsym ha hell
    (resistance_thresholds_separate hε hεup hδ hδup).2.1 J O hJ hperiodic htrial hcomplement

/-- The two comparison phases give one omission at every energy in the window. -/
theorem noFlatOn_of_form_comparisons (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25)
    (J : (Fin 2 → ℂ) →ₗ[ℂ] formGraph 0) (O : formGraph 0 →ₗ[ℂ] (Fin 2 → ℂ))
    (hJ : Function.Injective J)
    (hperiodic : ∀ u : FormVector 0, mFourierCoeff u.val 0 = 0 →
      periodicLower ε δ * ‖u.val‖^2 ≤ (weakForm A u u).re)
    (htrial : ∀ z : Fin 2 → ℂ, let u := fibreChart (halfPeriodPhase 1) (J z)
      (weakForm A u u).re ≤ antiperiodicUpper ε δ * ‖u.val‖^2)
    (hcomplement : ∀ g : formGraph 0, O g = 0 → let u := fibreChart (halfPeriodPhase 1) g
      (Real.pi^2/4)*‖u.val‖^2 ≤ (weakForm A u u).re) :
    NoFlatOn A (Ico 0 (Real.pi^2/4)) := by
  intro E hE
  by_cases h : Present A 0 E
  · exact ⟨halfPeriodPhase 1,fun h' =>
      comparison_phases_disjoint_of_form_comparisons A hA hsym ha hell hε hεup hδ hδup
        J O hJ hperiodic htrial hcomplement E hE ⟨h,h'⟩⟩
  · exact ⟨0,h⟩

end PeriodicAcoustic.Class540
