import PeriodicAcoustic.R091TimeGauge
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual temporal orbit averages and the retained longitude tag. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Interval Topology

namespace PeriodicAcoustic.R090

def timeIndex {ι : Type*} [Fintype ι] (m : ι → ℤ) : (ι → ℤ) →+ ℤ where
  toFun k := ∑ i, m i*k i
  map_zero' := by simp
  map_add' j k := by simp [mul_add,Finset.sum_add_distrib]

def timeDivisor (n : ℤ) : ℂ := (n : ℂ)*(2*(Real.pi : ℂ)*Complex.I)

def timeWave (n : ℤ) (s : ℝ) : ℂ := Complex.exp ((s : ℂ)*timeDivisor n)

theorem actualOrbit_wave {ι : Type*} [Fintype ι] (m k : ι → ℤ) (s : ℝ) :
    (∏ i, timeWave (k i) ((m i : ℝ)*s)) = timeWave (timeIndex m k) s := by
  unfold timeWave
  rw [← Complex.exp_sum]
  congr 1
  unfold timeDivisor
  change _ = (s : ℂ)*((↑(∑ i, m i*k i : ℤ))*(2*↑Real.pi*Complex.I))
  push_cast
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem timeWave_eq_fourier (n : ℤ) (s : ℝ) :
    timeWave n s = fourier (T := 1) n (s : UnitAddCircle) := by
  rw [fourier_coe_apply]
  unfold timeWave timeDivisor
  push_cast
  congr 1
  norm_num
  ring

theorem timeWave_average (n : ℤ) :
    (∫ s in (0 : ℝ)..1, timeWave n s) = if n = 0 then 1 else 0 := by
  have hInt := fourierCoeff_eq_intervalIntegral (fun t : UnitAddCircle => fourier n t) 0 0
  have hCoeff := congrFun (fourierCoeff_fourier (T := 1) n) 0
  simp only [neg_zero,fourier_zero,one_smul,zero_add,div_one,smul_eq_mul,one_mul] at hInt
  rw [hInt] at hCoeff
  simp only [timeWave_eq_fourier]
  rw [hCoeff]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

def timeOrbitPolynomial {J : Type*} (S : Finset J) (index : J → ℤ)
    (a : J → ℂ) (s : ℝ) : ℂ := ∑ j ∈ S, a j*timeWave (index j) s

def resonantMean {J : Type*} (S : Finset J) (index : J → ℤ)
    (a : J → ℂ) : ℂ := ∑ j ∈ S, if index j = 0 then a j else 0

/-- The temporal mean is computed on the physical circle. Every exact
integer resonance is retained, without a restriction on its length. -/
theorem timeOrbitPolynomial_average {J : Type*} (S : Finset J) (index : J → ℤ) (a : J → ℂ) :
    (∫ s in (0 : ℝ)..1, timeOrbitPolynomial S index a s) = resonantMean S index a := by
  unfold timeOrbitPolynomial resonantMean
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul,timeWave_average]
    split <;> simp
  · intro j _
    apply Continuous.intervalIntegrable
    unfold timeWave
    fun_prop

private theorem timeDivisor_ne_zero {n : ℤ} (hn : n ≠ 0) : timeDivisor n ≠ 0 := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  exact mul_ne_zero hnC (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)

theorem timeDivisor_norm_lower {n : ℤ} (hn : n ≠ 0) :
    2*Real.pi ≤ ‖timeDivisor n‖ := by
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hn' : 1 ≤ |n| := Int.add_one_le_iff.mpr (abs_pos.mpr hn)
  have hnR : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn'
  unfold timeDivisor
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,htwo,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have hnC : ‖(n : ℂ)‖ = |(n : ℝ)| := by
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  rw [hnC]
  exact le_mul_of_one_le_left (by positivity) hnR

private theorem timeWave_hasDerivAt (n : ℤ) (s : ℝ) :
    HasDerivAt (timeWave n) (timeDivisor n*timeWave n s) s := by
  have hreal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) s :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)
  have hinner := hreal.mul_const (timeDivisor n)
  have h := (Complex.hasDerivAt_exp ((s : ℂ)*timeDivisor n)).hasFDerivAt.restrictScalars ℝ
  have hh := h.comp_hasDerivAt s hinner
  have hval : (ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (timeWave n s))) (1*timeDivisor n) =
      timeDivisor n*timeWave n s := by
    change (1*timeDivisor n)*timeWave n s = _
    rw [one_mul]
  change HasDerivAt (timeWave n) ((ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (timeWave n s))) (1*timeDivisor n)) s at hh
  rwa [hval] at hh

def centeredPrimitiveCoeff (a : ℂ) (n : ℤ) : ℂ :=
  if n = 0 then 0 else a/timeDivisor n

theorem centeredPrimitiveCoeff_weighted (a : ℂ) (n : ℤ) :
    timeDivisor n * centeredPrimitiveCoeff a n = if n = 0 then 0 else a := by
  by_cases hn : n = 0
  · simp [centeredPrimitiveCoeff,hn]
  · simp [centeredPrimitiveCoeff,hn,mul_div_cancel₀ a (timeDivisor_ne_zero hn)]

theorem centeredPrimitiveCoeff_norm_le (a : ℂ) (n : ℤ) :
    ‖centeredPrimitiveCoeff a n‖ ≤ ‖a‖/(2*Real.pi) := by
  by_cases hn : n = 0
  · simp only [centeredPrimitiveCoeff,hn,ite_true,norm_zero]
    positivity
  · rw [centeredPrimitiveCoeff,ite_eq_right hn,norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (timeDivisor_norm_lower hn)

/-- The primitive derivative recovers the actual orbital waveform with
its resonant average removed. -/
theorem timeOrbit_centeredPrimitive_derivative {J : Type*} (S : Finset J) (index : J → ℤ)
    (a : J → ℂ) (s : ℝ) :
    HasDerivAt (timeOrbitPolynomial S index (fun j => centeredPrimitiveCoeff (a j) (index j)))
      (timeOrbitPolynomial S index a s-resonantMean S index a) s := by
  have h := HasDerivAt.fun_sum (u := S) fun j _ =>
    (timeWave_hasDerivAt (index j) s).const_mul (centeredPrimitiveCoeff (a j) (index j))
  apply h.congr_deriv
  unfold timeOrbitPolynomial resonantMean
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,mul_comm (centeredPrimitiveCoeff _ _) (timeDivisor _),centeredPrimitiveCoeff_weighted]
  by_cases hn : index j = 0
  · simp [hn,timeWave,timeDivisor]
  · simp [hn]

theorem timeOrbit_centeredPrimitive_average {J : Type*} (S : Finset J) (index : J → ℤ)
    (a : J → ℂ) :
    (∫ s in (0 : ℝ)..1,
      timeOrbitPolynomial S index (fun j => centeredPrimitiveCoeff (a j) (index j)) s) = 0 := by
  rw [timeOrbitPolynomial_average]
  unfold resonantMean
  apply Finset.sum_eq_zero
  intro j _
  by_cases hn : index j = 0 <;> simp [centeredPrimitiveCoeff,hn]

private theorem timeWave_norm (n : ℤ) (s : ℝ) : ‖timeWave n s‖ = 1 := by
  simp only [timeWave_eq_fourier,fourier_apply,Circle.norm_coe]

def timeOrbitSeries {J : Type*} (index : J → ℤ) (a : J → ℂ) (s : ℝ) : ℂ :=
  ∑' j, a j*timeWave (index j) s

def resonantSeriesMean {J : Type*} (index : J → ℤ) (a : J → ℂ) : ℂ :=
  ∑' j, if index j = 0 then a j else 0

/-- Absolute summability suffices for the same exact orbital mean of the
full series. There is no truncation of the resonant labels. -/
theorem timeOrbitSeries_average {J : Type*} [Countable J] (index : J → ℤ) (a : J → ℂ)
    (hA : Summable fun j => ‖a j‖) :
    (∫ s in (0 : ℝ)..1, timeOrbitSeries index a s) = resonantSeriesMean index a := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let f (j : J) (s : ℝ) := a j*timeWave (index j) s
  have hInt (j : J) : Integrable (f j) μ := by
    change IntegrableOn (f j) (Ioc (0 : ℝ) 1) volume
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    apply Continuous.intervalIntegrable
    unfold f timeWave
    fun_prop
  have hnorm (j : J) : (∫ s, ‖f j s‖ ∂μ) = ‖a j‖ := by
    simp only [f,norm_mul,timeWave_norm,mul_one]
    simp [μ]
  have hsum : Summable fun j => ∫ s, ‖f j s‖ ∂μ := hA.congr (fun j => (hnorm j).symm)
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ s, ∑' j, f j s ∂μ) = _
  rw [← integral_tsum_of_summable_integral_norm hInt hsum]
  apply tsum_congr
  intro j
  have h : (∫ s in (0 : ℝ)..1, f j s) = if index j = 0 then a j else 0 := by
    unfold f
    rw [intervalIntegral.integral_const_mul,timeWave_average]
    split <;> simp
  rwa [intervalIntegral.integral_of_le zero_le_one] at h

theorem timeOrbitSeries_centeredPrimitive_derivative {J : Type*}
    (index : J → ℤ) (a : J → ℂ) (hA : Summable fun j => ‖a j‖) (s : ℝ) :
    HasDerivAt (timeOrbitSeries index (fun j => centeredPrimitiveCoeff (a j) (index j)))
      (timeOrbitSeries index a s-resonantSeriesMean index a) s := by
  let p (j : J) := centeredPrimitiveCoeff (a j) (index j)
  let f (j : J) (t : ℝ) := p j*timeWave (index j) t
  let g (j : J) (t : ℝ) := if index j = 0 then 0 else a j*timeWave (index j) t
  have hD (j : J) (t : ℝ) : HasDerivAt (f j) (g j t) t := by
    have hd := (timeWave_hasDerivAt (index j) t).const_mul (p j)
    apply hd.congr_deriv
    unfold g
    rw [← mul_assoc,mul_comm (p j) (timeDivisor _),show p j = _ from rfl,centeredPrimitiveCoeff_weighted]
    split <;> simp
  have hB (j : J) (t : ℝ) : ‖g j t‖ ≤ ‖a j‖ := by
    unfold g
    split <;> simp [timeWave_norm]
  have h0 : Summable fun j => f j 0 :=
    (hA.mul_right (1/(2*Real.pi))).of_norm_bounded (fun j => by
      simp only [f,norm_mul,timeWave_norm,mul_one,mul_one_div]
      exact centeredPrimitiveCoeff_norm_le _ _)
  have hf := hasDerivAt_tsum hA hD hB h0 s
  apply hf.congr_deriv
  have hO : Summable (fun j => a j*timeWave (index j) s) :=
    hA.of_norm_bounded (fun j => by simp [timeWave_norm])
  have hR : Summable (fun j => if index j = 0 then a j else 0) :=
    hA.of_norm_bounded (fun j => by split <;> simp)
  unfold timeOrbitSeries resonantSeriesMean
  rw [← hO.tsum_sub hR]
  apply tsum_congr
  intro j
  by_cases hn : index j = 0 <;> simp [g,hn,timeWave,timeDivisor]

theorem timeOrbitSeries_centeredPrimitive_average {J : Type*} [Countable J]
    (index : J → ℤ) (a : J → ℂ) (hA : Summable fun j => ‖a j‖) :
    (∫ s in (0 : ℝ)..1,
      timeOrbitSeries index (fun j => centeredPrimitiveCoeff (a j) (index j)) s) = 0 := by
  have h := Summable.of_nonneg_of_le
    (fun j => norm_nonneg (centeredPrimitiveCoeff (a j) (index j)))
    (fun j => by simpa only [mul_one_div] using centeredPrimitiveCoeff_norm_le (a j) (index j))
    (hA.mul_right (1/(2*Real.pi)))
  rw [timeOrbitSeries_average _ _ h]
  unfold resonantSeriesMean
  have he (j : J) : (if index j = 0 then centeredPrimitiveCoeff (a j) (index j) else 0) = 0 := by
    by_cases hn : index j = 0 <;> simp [centeredPrimitiveCoeff,hn]
  simp only [he,tsum_zero]

/-- A character compatible with the chosen short exact time relations
descends to their quotient, as does the physical index. -/
theorem compatibleShortRelations_descend
    {L G : Type*} [AddCommGroup L] [AddCommGroup G]
    (index : L →+ ℤ) (phase : L →+ G) (short : Set L)
    (hcompat : ∀ j ∈ short, index j = 0 → phase j = 0) :
    let K := AddSubgroup.closure {j ∈ short | index j = 0}
    ∃ (i : L ⧸ K →+ ℤ) (p : L ⧸ K →+ G),
      i.comp (QuotientAddGroup.mk' K) = index ∧ p.comp (QuotientAddGroup.mk' K) = phase := by
  let K := AddSubgroup.closure {j ∈ short | index j = 0}
  have hKindex : K ≤ index.ker := by
    intro j hj
    exact (AddSubgroup.mem_closure.mp hj) index.ker (fun _ hk => hk.2)
  have hKphase : K ≤ phase.ker := by
    intro j hj
    exact (AddSubgroup.mem_closure.mp hj) phase.ker (fun k hk => hcompat k hk.1 hk.2)
  exact ⟨QuotientAddGroup.lift K index hKindex,QuotientAddGroup.lift K phase hKphase,rfl,rfl⟩

/-- Weak shifts have zero longitude label, hence keep every nonzero
longitude label of a carried connection. -/
theorem weakShift_preserves_longitude {L : Type*} [AddCommGroup L]
    (longitude : L →+ ℤ) {j w : L} (hw : longitude w = 0) :
    longitude (w+j) = longitude j := by rw [map_add,hw,zero_add]

theorem longitudinalConnection_change_divisor
    {E F : Type*} [MetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E → F) {x y : E} {s : Set E} {K : NNReal} (hLip : LipschitzOnWith K a s)
    (hx : x ∈ s) (hy : y ∈ s) {ε N : ℝ}
    (hN : 0 < N) (hε : dist x y ≤ |ε|) :
    ‖N⁻¹ • a x-N⁻¹ • a y‖ ≤ (K : ℝ)*|ε|/N := by
  have h' : ‖a x-a y‖ ≤ (K : ℝ)*dist x y := by
    simpa only [dist_eq_norm] using hLip.dist_le_mul x hx y hy
  have h := h'.trans (mul_le_mul_of_nonneg_left hε (NNReal.coe_nonneg K))
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hN.le)]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hN.le)).trans_eq ?_
  ring

/-- The change of a connection at scale N⁻¹ is ordinary size when
the change of the temporal root is at most a multiple of dN. -/
theorem longitudinalConnection_change_le
    {E F : Type*} [MetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E → F) {x y : E} {s : Set E} {K : NNReal} (hLip : LipschitzOnWith K a s)
    (hx : x ∈ s) (hy : y ∈ s) {ε d N A : ℝ}
    (hN : 0 < N) (hε : dist x y ≤ |ε|) (hscale : |ε| ≤ A*d*N) :
    ‖N⁻¹ • a x-N⁻¹ • a y‖ ≤ (K : ℝ)*A*d := by
  apply (longitudinalConnection_change_divisor a hLip hx hy hN hε).trans
  apply (div_le_iff₀ hN).mpr
  convert mul_le_mul_of_nonneg_left hscale (NNReal.coe_nonneg K) using 1
  ring

/-- An axial-momentum-independent generator sees only the angular step,
with no bound on the axial displacement. -/
theorem axialIndependent_difference_eq
    {E F : Type*} [AddGroup E] [Sub F] (G : E → F)
    (η a : ℝ) (y b : E) :
    (fun q : ℝ × E => G q.2) (η+a,y+b)-(fun q : ℝ × E => G q.2) (η,y) = G (y+b)-G y := rfl

end PeriodicAcoustic.R090
