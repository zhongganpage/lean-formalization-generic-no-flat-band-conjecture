import PeriodicAcoustic.Class51OddTrialMatrix
import PeriodicAcoustic.Class51ComparisonArithmetic
import PeriodicAcoustic.WeightedTestedRows

/-! The twelve-mode odd trial in the actual weak fibre, with the
first-transverse factor left unnormalized since it cancels from the quotient. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class51

open Class49

attribute [local instance] circleHaarMeasureSpace

private abbrev TrialLabel := Fin 6 × Fin 2

private def trialAxial (i : Fin 6) : ℤ := ![-5,-3,-1,1,3,5] i

private def trialIndex (p : TrialLabel) : Index :=
  g (trialAxial p.1) ((p.2 : ℤ)-1) ((trialAxial p.1-1)/2)

private theorem trialIndex_injective : Function.Injective trialIndex := by
  decide +kernel

private theorem trialIndex_odd (p : TrialLabel) : trialIndex p 0 % 2 = 1 := by
  have h : ∀ q : TrialLabel, trialIndex q 0 % 2 = 1 := by decide +kernel
  exact h p

private def trialAmp (p : TrialLabel) : ℚ := ![23/1000,-12/100,1,1,-12/100,23/1000] p.1

private def trialAmpC (p : TrialLabel) : ℂ := ((trialAmp p : ℝ) : ℂ)

private def oddTrialGraph : formGraph 0 :=
  ∑ p, trialAmpC p • fourierGraphMode (trialIndex p)

/-- The prescribed all-odd weak trial at the Class 51 real phase. -/
def oddTrial : FormVector sidePhase :=
  fibreChart sidePhase oddTrialGraph

private theorem oddTrial_value : oddTrial.val = formGraphValue 0 oddTrialGraph :=
  chart_value sidePhase oddTrialGraph

private def trialMassQ : ℚ := ∑ p, trialAmp p ^ 2

private def trialEnergyQ : ℚ :=
  ∑ p, ∑ q, trialAmp p * sidePhaseRationalEntry (trialIndex p) (trialIndex q) * trialAmp q

private theorem trialMassQ_value : trialMassQ = 1014929/250000 := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3500000 in
private theorem trialEnergyQ_value : trialEnergyQ = 4795521/250000 := by
  decide +kernel

private theorem oddTrial_mass_q : ‖oddTrial.val‖^2 = (trialMassQ : ℝ) := by
  have horth := mFourierBasis.orthonormal.comp trialIndex trialIndex_injective
  have hi := horth.inner_sum trialAmpC trialAmpC Finset.univ
  change inner ℂ (∑ p, trialAmpC p • mFourierBasis (trialIndex p))
    (∑ p, trialAmpC p • mFourierBasis (trialIndex p)) =
      ∑ p, conj (trialAmpC p)*trialAmpC p at hi
  rw [oddTrial_value,norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [oddTrialGraph,map_sum,map_smul,fourierGraphMode_value]
  rw [hi]
  change (∑ p, conj (trialAmpC p)*trialAmpC p).re = _
  simp only [trialMassQ,trialAmpC,Complex.re_sum,Complex.conj_ofReal,← Complex.ofReal_mul,
    Complex.ofReal_re,Rat.cast_sum,Rat.cast_mul,pow_two]

theorem oddTrial_value_ne_zero : oddTrial.val ≠ 0 := by
  intro h
  have hm := oddTrial_mass_q
  rw [h,trialMassQ_value] at hm
  norm_num at hm

theorem oddTrial_odd_support (n : Index) (hn : n 0 % 2 ≠ 1) :
    mFourierCoeff oddTrial.val n = 0 := by
  rw [oddTrial_value,← coefficientCLM_apply]
  simp only [oddTrialGraph,map_sum,map_smul,coefficientCLM_apply,fourierGraphMode_coeff]
  apply Finset.sum_eq_zero
  intro p _
  have hpn : n ≠ trialIndex p := by
    intro h
    subst n
    exact hn (trialIndex_odd p)
  rw [ite_eq_right hpn,smul_zero]

theorem oddTrial_zeroAxialMean : ZeroAxialMean oddTrial.val := by
  intro n hn
  exact oddTrial_odd_support n (by rw [hn]; decide)

private theorem oddTrial_energy_q :
    (weakForm tensor.field oddTrial oddTrial).re = Real.pi^2*(trialEnergyQ : ℝ) := by
  let P := formPencil tensor.field tensor.boundedField 0 sidePhase
  let U (p : TrialLabel) := fourierGraphMode (trialIndex p)
  have hP : inner ℂ oddTrialGraph (P oddTrialGraph) = weakForm tensor.field oddTrial oddTrial := by
    rw [inner_formPencil_physical]
    simp [oddTrial,chart_apply]
  have hMode (p q : TrialLabel) :
      inner ℂ (U p) (P (U q)) = tensor.blochEntry sidePhase (trialIndex p) (trialIndex q) := by
    simp only [P,U,inner_formPencil_physical,fourierGraphMode_shift,Complex.ofReal_zero,zero_mul,sub_zero,
      weakForm_matrix_element,TrigTensor.blochEntry]
  have hEntry (p q : TrialLabel) :
      (inner ℂ (trialAmpC p • U p) (P (trialAmpC q • U q))).re =
        Real.pi^2*((trialAmp p*sidePhaseRationalEntry (trialIndex p) (trialIndex q)*trialAmp q : ℚ) : ℝ) := by
    have h₁ := inner_smul_left (U p) (P (trialAmpC q • U q)) (trialAmpC p)
    rw [h₁,map_smul]
    rw [inner_smul_right (U p) (P (U q)) (trialAmpC q),hMode]
    simp only [trialAmpC,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,add_zero,sidePhaseRationalEntry_spec,
      Rat.cast_mul]
    ring
  rw [← hP]
  change (inner ℂ (∑ p, trialAmpC p • U p) (P (∑ q, trialAmpC q • U q))).re = _
  simp only [map_sum,sum_inner,inner_sum,Complex.re_sum,hEntry,trialEnergyQ,Rat.cast_sum,Finset.mul_sum]
  exact Finset.sum_comm

/-- Exact physical Rayleigh equality for the trial in the original class. -/
theorem oddTrial_energy :
    (weakForm tensor.field oddTrial oddTrial).re = trialQuotient*Real.pi^2*‖oddTrial.val‖^2 := by
  rw [oddTrial_energy_q,oddTrial_mass_q,trialMassQ_value,trialEnergyQ_value,trialQuotient_lt.1]
  norm_num
  ring

/-- The strict quotient bound used to put the first odd trial below the interval. -/
theorem oddTrial_energy_lt :
    (weakForm tensor.field oddTrial oddTrial).re < (473/100)*Real.pi^2*‖oddTrial.val‖^2 := by
  rw [oddTrial_energy]
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right trialQuotient_lt.2 (sq_pos_of_pos Real.pi_pos))
    (sq_pos_of_pos (norm_pos_iff.mpr oddTrial_value_ne_zero))

end PeriodicAcoustic.Class51
