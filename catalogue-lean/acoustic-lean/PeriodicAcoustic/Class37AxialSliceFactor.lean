import PeriodicAcoustic.Class37CirclePolynomialMomentum
import PeriodicAcoustic.Class37PositiveLaurent

/-! The sharp finite-degree positive axial bound on an individual
circle slice. The polynomial factor is chosen for this slice alone. -/

noncomputable section

open Filter MeasureTheory Polynomial UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace
local instance axialFactorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem axialSliceFourierCoeff_star (α : Cell → ℝ) (y : TransverseCell) (j : ℤ) :
    axialSliceFourierCoeff α y (-j) = star (axialSliceFourierCoeff α y j) := by
  change axialSliceFourierCoeff α y (-j) = conj (axialSliceFourierCoeff α y j)
  unfold axialSliceFourierCoeff fourierCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    simp only [neg_neg,smul_eq_mul,map_mul,Complex.conj_ofReal,fourier_neg,Complex.conj_conj]

/-- Each positive finite-degree axial slice admits an outer polynomial factor. -/
theorem exists_outer_factor_axial_slice {α : Cell → ℝ} (hα : Continuous α)
    (hpos : ∀ x, 0 < α x) {M : ℕ} (hdegree : AxialProfileDegree M α) (y : TransverseCell) :
    ∃ (roots : List ℂ) (c : ℝ), roots.length ≤ M ∧ 0 < c ∧ (∀ r ∈ roots, 1 < ‖r‖) ∧
      ∀ t : UnitAddCircle, α (axialCirclePoint t y) = c*‖circlePolynomialValue (linearFactorPolynomial roots) t‖^2 := by
  let a := axialSliceFourierCoeff α y
  have hEval (t : UnitAddCircle) : axialLaurentValue M a (fourier 1 t) = (α (axialCirclePoint t y) : ℂ) := by
    simpa only [axialLaurentValue,fourier_zpow_one,a] using (axialSlice_eq_fourierPolynomial_of_degree hα hdegree y t).symm
  have hPositive (z : ℂ) (hz : ‖z‖ = 1) : ∃ w : ℝ, 0 < w ∧ axialLaurentValue M a z = (w : ℂ) := by
    obtain ⟨t,rfl⟩ := exists_fourier_one_eq hz
    exact ⟨α (axialCirclePoint t y),hpos _,hEval t⟩
  obtain ⟨roots,c,hD,hc,hout,hvalue⟩ := exists_positive_outerFactor_axialLaurent M a
    (axialSliceFourierCoeff_star α y) hPositive
  refine ⟨roots,c,hD,hc,hout,fun t => ?_⟩
  have hnorm : ‖fourier 1 t‖ = 1 := by rw [fourier_one]; exact Circle.norm_coe _
  exact Complex.ofReal_injective ((hEval t).symm.trans (hvalue (fourier 1 t) hnorm))

private theorem circle_antifactor_pointwise (V F P PF : ℂ) :
    ‖F‖^2*(conj V*P).re =
      (conj (F*V)*(PF*V+F*P)).re - ‖V‖^2*(conj F*PF).re := by
  have h₁ : conj (F*V)*(PF*V+F*P) = (conj V*V)*(conj F*PF)+(conj F*F)*(conj V*P) := by
    rw [map_mul]
    ring
  rw [h₁,← Complex.normSq_eq_conj_mul_self,← Complex.normSq_eq_conj_mul_self]
  simp only [Complex.normSq_eq_norm_sq,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  ring

/-- A bound on the phase derivative of a single slice factor gives a
signed form lower bound without requiring a transverse choice of factors. -/
theorem axialSlice_polynomial_anticommutator_lower_of_factor {α : Cell → ℝ} (hα : Continuous α)
    {a c K : ℝ} (hfloor : ∀ x, a ≤ α x) (hc : 0 < c) {N : ℕ}
    (hK : K ≤ 2*Real.pi*((N : ℝ)+1)) (y : TransverseCell) (F : ℂ[X])
    (hαF : ∀ t : UnitAddCircle, α (axialCirclePoint t y) = c*‖circlePolynomialValue F t‖^2)
    (hPhase : ∀ t : UnitAddCircle, (conj (circlePolynomialValue F t)*circlePolynomialMomentum F t).re ≤
      K*‖circlePolynomialValue F t‖^2)
    (u : ℂ[X]) (hu : ∀ n ≤ N, u.coeff n = 0) :
    (2*(2*Real.pi*((N : ℝ)+1)-K))*a*(∫ t, ‖circlePolynomialValue u t‖^2) ≤
      ∫ t, 2*α (axialCirclePoint t y)*(conj (circlePolynomialValue u t)*circlePolynomialMomentum u t).re := by
  let z := F*u
  let C : ℝ := 2*(2*Real.pi*((N : ℝ)+1)-K)
  let αy : UnitAddCircle → ℝ := fun t => α (axialCirclePoint t y)
  let U := circlePolynomialValue u
  let DU := circlePolynomialMomentum u
  let Z := circlePolynomialValue z
  let DZ := circlePolynomialMomentum z
  let q : UnitAddCircle → ℝ := fun t => (conj (Z t)*DZ t).re
  have hC : 0 ≤ C := mul_nonneg (by positivity) (sub_nonneg.mpr hK)
  have hαy : Continuous αy := hα.comp (continuous_pi fun i =>
    Fin.cases continuous_id (fun _ => continuous_const) i)
  have hU : Continuous U := circlePolynomialValue_continuous _
  have hDU : Continuous DU := circlePolynomialMomentum_continuous _
  have hZ : Continuous Z := circlePolynomialValue_continuous _
  have hDZ : Continuous DZ := circlePolynomialMomentum_continuous _
  have hq : Continuous q := Complex.continuous_re.comp ((Complex.continuous_conj.comp hZ).mul hDZ)
  have hUi : Integrable (fun t => ‖U t‖^2) := (hU.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZi : Integrable (fun t => ‖Z t‖^2) := (hZ.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hqi : Integrable q := hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFactor (t : UnitAddCircle) : ‖Z t‖^2 = ‖circlePolynomialValue F t‖^2*‖U t‖^2 := by
    change ‖circlePolynomialValue (F*u) t‖^2 = _
    rw [circlePolynomialValue_mul,norm_mul,mul_pow]
  have hflo : a*(∫ t, ‖U t‖^2) ≤ c*(∫ t, ‖Z t‖^2) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_mono_ae (hUi.const_mul a) (hZi.const_mul c)
    apply Eventually.of_forall
    intro t
    have hAt : αy t = c*‖circlePolynomialValue F t‖^2 := hαF t
    change a*‖U t‖^2 ≤ c*‖Z t‖^2
    rw [hFactor,← mul_assoc,← hAt]
    exact mul_le_mul_of_nonneg_right (hfloor _) (sq_nonneg _)
  have hZmom := circlePolynomialMomentum_lower_positive z N (circlePolynomial_mul_coeff_lower_zero F u N hu)
  have hPoint (t : UnitAddCircle) : 2*c*(q t-K*‖Z t‖^2) ≤
      2*αy t*(conj (U t)*DU t).re := by
    have hαt : αy t = c*‖circlePolynomialValue F t‖^2 := hαF t
    have he : ‖circlePolynomialValue F t‖^2*(conj (U t)*DU t).re =
        q t - ‖U t‖^2*(conj (circlePolynomialValue F t)*circlePolynomialMomentum F t).re := by
      unfold q
      change _ = (conj (circlePolynomialValue (F*u) t)*circlePolynomialMomentum (F*u) t).re-_
      rw [circlePolynomialValue_mul,circlePolynomialMomentum_mul]
      exact circle_antifactor_pointwise (U t) (circlePolynomialValue F t) (DU t) (circlePolynomialMomentum F t)
    have hLoss := mul_le_mul_of_nonneg_left (hPhase t) (sq_nonneg ‖U t‖)
    rw [hFactor]
    have hLoss' : K*(‖circlePolynomialValue F t‖^2*‖U t‖^2) ≥
        ‖U t‖^2*(conj (circlePolynomialValue F t)*circlePolynomialMomentum F t).re := by
      nlinarith only [hLoss]
    calc
      _ ≤ 2*c*(q t - ‖U t‖^2*(conj (circlePolynomialValue F t)*circlePolynomialMomentum F t).re) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hLoss' _) (by positivity)
      _ = _ := by rw [← he,hαt]; ring
  have hRhs : Integrable (fun t => 2*αy t*(conj (U t)*DU t).re) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (continuous_const.mul hαy).mul (Complex.continuous_re.comp ((Complex.continuous_conj.comp hU).mul hDU))
  have hInt := integral_mono_ae ((hqi.sub (hZi.const_mul K)).const_mul (2*c)) hRhs
    (Eventually.of_forall hPoint)
  rw [integral_const_mul] at hInt
  change 2*c*(∫ t, q t-K*‖Z t‖^2) ≤ _ at hInt
  rw [integral_sub hqi (hZi.const_mul K),integral_const_mul] at hInt
  change C*a*(∫ t, ‖U t‖^2) ≤ _
  calc
    _ = C*(a*(∫ t, ‖U t‖^2)) := by ring
    _ ≤ C*(c*(∫ t, ‖Z t‖^2)) := mul_le_mul_of_nonneg_left hflo hC
    _ = 2*c*((2*Real.pi*((N : ℝ)+1))*(∫ t, ‖Z t‖^2)-K*(∫ t, ‖Z t‖^2)) := by
      dsimp only [C]
      ring
    _ ≤ 2*c*((∫ t, q t)-K*(∫ t, ‖Z t‖^2)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hZmom _) (by positivity)
    _ ≤ _ := hInt

/-- The degree-`M` lower bound for polynomials above the positive axial cutoff. -/
theorem axialSlice_polynomial_anticommutator_lower {α : Cell → ℝ} (hα : Continuous α)
    {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x)
    {M N : ℕ} (hdegree : AxialProfileDegree M α) (hMN : M ≤ 2*(N+1)) (y : TransverseCell)
    (u : ℂ[X]) (hu : ∀ n ≤ N, u.coeff n = 0) :
    2*Real.pi*(2*((N : ℝ)+1)-M)*a*(∫ t, ‖circlePolynomialValue u t‖^2) ≤
      ∫ t, 2*α (axialCirclePoint t y)*(conj (circlePolynomialValue u t)*circlePolynomialMomentum u t).re := by
  obtain ⟨roots,c,hD,hc,hout,hαF⟩ := exists_outer_factor_axial_slice hα
    (fun x => ha.trans_le (hfloor x)) hdegree y
  have hM : (M : ℝ) ≤ 2*((N : ℝ)+1) := by exact_mod_cast hMN
  have hK : Real.pi*M ≤ 2*Real.pi*((N : ℝ)+1) := by
    calc
      _ ≤ Real.pi*(2*((N : ℝ)+1)) := mul_le_mul_of_nonneg_left hM Real.pi_pos.le
      _ = _ := by ring
  have hPhase (t : UnitAddCircle) :
      let F := linearFactorPolynomial roots
      (conj (circlePolynomialValue F t)*circlePolynomialMomentum F t).re ≤
        (Real.pi*M)*‖circlePolynomialValue F t‖^2 := by
    have ht : ‖fourier 1 t‖ = 1 := by rw [fourier_one]; exact Circle.norm_coe _
    have hr := linearFactorPolynomial_phaseFlux_le roots (fourier 1 t) ht hout
    have hp : (Real.pi*(roots.length : ℝ)) ≤ Real.pi*M :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hD) Real.pi_pos.le
    dsimp only at hr ⊢
    simp only [circlePolynomialValue,circlePolynomialMomentum,Complex.normSq_eq_norm_sq] at hr ⊢
    exact hr.trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
  have h := axialSlice_polynomial_anticommutator_lower_of_factor hα hfloor hc hK y
    (linearFactorPolynomial roots) hαF hPhase u hu
  convert h using 1
  ring

/-- A finite family of positive axial modes is a polynomial together
with its angular momentum. The family may repeat an axial label. -/
theorem exists_circlePolynomial_of_positive_modes {ι : Type*} (S : Finset ι) (n : ι → ℤ) (g : ι → ℂ)
    {N : ℕ} (hn : ∀ i ∈ S, (N : ℤ) < n i) :
    ∃ p : ℂ[X], (∀ k ≤ N, p.coeff k = 0) ∧
      (∀ t : UnitAddCircle, circlePolynomialValue p t = ∑ i ∈ S, g i*fourier (n i) t) ∧
      (∀ t : UnitAddCircle, circlePolynomialMomentum p t =
        ∑ i ∈ S, (axialLabelMomentum (n i) : ℂ)*(g i*fourier (n i) t)) := by
  let p : ℂ[X] := ∑ i ∈ S, monomial (n i).toNat (g i)
  have hNat (i : ι) (hi : i ∈ S) : ((n i).toNat : ℤ) = n i :=
    Int.toNat_of_nonneg (by have := hn i hi; omega)
  have hp (k : ℕ) (hk : k ≤ N) : p.coeff k = 0 := by
    dsimp only [p]
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : (n i).toNat ≠ k := by have := hNat i hi; have := hn i hi; omega
    rw [coeff_monomial,ite_eq_right hne]
  have hU (t : UnitAddCircle) : circlePolynomialValue p t = ∑ i ∈ S, g i*fourier (n i) t := by
    dsimp only [p]
    rw [circlePolynomialValue_finsetSum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [circlePolynomialValue_monomial,hNat i hi]
  have hDU (t : UnitAddCircle) : circlePolynomialMomentum p t =
      ∑ i ∈ S, (axialLabelMomentum (n i) : ℂ)*(g i*fourier (n i) t) := by
    dsimp only [p]
    rw [circlePolynomialMomentum_finsetSum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [circlePolynomialMomentum_monomial,hNat i hi]
  exact ⟨p,hp,hU,hDU⟩

/-- The sharp Class 37 slice estimate for a finite family of modes.
The circle integrals use unit mass. -/
theorem axialSlice_finiteMode_anticommutator_lower {ι : Type*} (S : Finset ι) (n : ι → ℤ) (g : ι → ℂ)
    {α : Cell → ℝ} (hα : Continuous α) {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x)
    {M N : ℕ} (hdegree : AxialProfileDegree M α) (hMN : M ≤ 2*(N+1)) (y : TransverseCell)
    (hn : ∀ i ∈ S, (N : ℤ) < n i) :
    let U (t : UnitAddCircle) := ∑ i ∈ S, g i*fourier (n i) t
    let DU (t : UnitAddCircle) := ∑ i ∈ S, (axialLabelMomentum (n i) : ℂ)*(g i*fourier (n i) t)
    2*Real.pi*(2*((N : ℝ)+1)-M)*a*(∫ t, ‖U t‖^2) ≤
      ∫ t, 2*α (axialCirclePoint t y)*(conj (U t)*DU t).re := by
  obtain ⟨p,hp,hU,hDU⟩ := exists_circlePolynomial_of_positive_modes S n g hn
  simpa only [hU,hDU] using axialSlice_polynomial_anticommutator_lower hα ha hfloor hdegree hMN y p hp

end PeriodicAcoustic.Class37
