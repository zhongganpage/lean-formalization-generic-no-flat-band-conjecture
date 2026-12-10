import PeriodicAcoustic.Class97GraphReflection
import PeriodicAcoustic.Class31OpticalFourier
import PeriodicAcoustic.TrigTensor

/-! Exact phase and derivative denominator clearing for a periodic graph reflection. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate ContDiff

namespace PeriodicAcoustic.Class97

open Class31
open private evalTerms evalTerm mulTerm eval_terms_mul_left from PeriodicAcoustic.Class31OpticalFourier

/-- An exact finite expansion in torus characters with complex coefficients. -/
def FiniteComplexFourier (f : Cell → ℂ) : Prop :=
  ∃ L : List OpticalFourierTerm, ∀ x, f x = evalTerms x L

namespace FiniteComplexFourier

theorem ofReal {f : Cell → ℝ} (hf : FiniteRealFourier f) :
    FiniteComplexFourier (fun x => (f x : ℂ)) := hf

theorem constant (c : ℂ) : FiniteComplexFourier (fun _ => c) := by
  refine ⟨[(0, c)], fun x => ?_⟩
  simp [evalTerms, evalTerm, mFourier_zero]

theorem character (n : Index) : FiniteComplexFourier (mFourier n) := by
  refine ⟨[(n, 1)], fun x => ?_⟩
  simp [evalTerms, evalTerm]

theorem add {f g : Cell → ℂ} (hf : FiniteComplexFourier f) (hg : FiniteComplexFourier g) :
    FiniteComplexFourier (fun x => f x + g x) := by
  obtain ⟨L, hL⟩ := hf
  obtain ⟨K, hK⟩ := hg
  refine ⟨L ++ K, fun x => ?_⟩
  change f x + g x = _
  rw [hL, hK]
  simp [evalTerms]

theorem mul {f g : Cell → ℂ} (hf : FiniteComplexFourier f) (hg : FiniteComplexFourier g) :
    FiniteComplexFourier (fun x => f x * g x) := by
  obtain ⟨L, hL⟩ := hf
  obtain ⟨K, hK⟩ := hg
  refine ⟨L.flatMap (fun a => K.map (mulTerm a)), fun x => ?_⟩
  change f x * g x = _
  rw [hL, hK]
  clear hL
  induction L with
  | nil => simp [evalTerms]
  | cons a L ih =>
    rw [List.flatMap_cons]
    change (evalTerm x a + evalTerms x L) * evalTerms x K = _
    simp only [evalTerms, List.map_append, List.sum_append] at ih ⊢
    rw [← show evalTerms x L * evalTerms x K = _ from ih, add_mul]
    congr 1
    exact (eval_terms_mul_left x a K).symm

theorem conjugate {f : Cell → ℂ} (hf : FiniteComplexFourier f) :
    FiniteComplexFourier (fun x => conj (f x)) := by
  obtain ⟨L, hL⟩ := hf
  refine ⟨L.map (fun a => (-a.1, conj a.2)), fun x => ?_⟩
  change conj (f x) = _
  rw [hL]
  clear hL
  induction L with
  | nil => simp [evalTerms]
  | cons a L ih =>
    change conj (evalTerm x a + evalTerms x L) =
      evalTerm x (-a.1, conj a.2) + evalTerms x (L.map (fun b => (-b.1, conj b.2)))
    rw [map_add, ih]
    simp only [evalTerm, mFourier_neg, map_mul]

theorem re {f : Cell → ℂ} (hf : FiniteComplexFourier f) :
    FiniteRealFourier (fun x => (f x).re) := by
  change FiniteComplexFourier (fun x => ((f x).re : ℂ))
  have he : (fun x => ((f x).re : ℂ)) = fun x => (1 / 2 : ℂ) * (f x + conj (f x)) := by
    funext x
    rw [Complex.re_eq_add_conj]
    ring
  rw [he]
  exact (constant _).mul (hf.add hf.conjugate)

theorem sub {f g : Cell → ℂ} (hf : FiniteComplexFourier f) (hg : FiniteComplexFourier g) :
    FiniteComplexFourier (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add ((constant (-1)).mul hg)

theorem pow {f : Cell → ℂ} (hf : FiniteComplexFourier f) (n : ℕ) :
    FiniteComplexFourier (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using constant 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem finset_sum {ι : Type*} (S : Finset ι) (f : ι → Cell → ℂ)
    (hf : ∀ i ∈ S, FiniteComplexFourier (f i)) :
    FiniteComplexFourier (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using constant 0
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem smooth {f : Cell → ℂ} (hf : FiniteComplexFourier f) : SmoothPeriodicScalar f := by
  obtain ⟨L, hL⟩ := hf
  unfold SmoothPeriodicScalar
  simp_rw [Function.comp_def, hL]
  clear hL
  induction L with
  | nil => exact contDiff_const
  | cons a L ih =>
    change ContDiff ℝ ∞ (fun y =>
      a.2 * mFourier a.1 (torusProjection y) + evalTerms (torusProjection y) L)
    apply (contDiff_const.mul ?_).add ih
    simp only [mFourier, ContinuousMap.coe_mk, torusProjection, fourier_coe_apply]
    apply contDiff_prod
    intro i _
    exact Complex.contDiff_exp.comp
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))).div_const _)

private def waveDerivativeTerm (j : Fin 3) (p : OpticalFourierTerm) : OpticalFourierTerm :=
  (p.1,p.2*(((2*Real.pi*(p.1 j : ℝ) : ℝ) : ℂ)*Complex.I))

private theorem waveList_hasDerivAt (L : List OpticalFourierTerm) (x : Cell) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => (L.map (fun p => p.2*mFourier p.1 (x+coordinateShift j t))).sum)
      ((L.map (fun p => (waveDerivativeTerm j p).2*mFourier p.1 x)).sum) 0 := by
  induction L with
  | nil => simpa using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  | cons p L ih =>
      have hp := (wave_translation_deriv p.1 j x 0).const_mul p.2
      simp only [coordinateShift_zero,add_zero] at hp
      have h := hp.add ih
      change HasDerivAt (fun t : ℝ => p.2*mFourier p.1 (x+coordinateShift j t) +
        (L.map (fun q => q.2*mFourier q.1 (x+coordinateShift j t))).sum) _ 0 at h
      simpa only [List.map_cons,List.sum_cons,waveDerivativeTerm,mul_assoc] using h

theorem coordinateDerivative {f : Cell → ℂ} (hf : FiniteComplexFourier f) (j : Fin 3) :
    FiniteComplexFourier (coordinateDeriv j f) := by
  obtain ⟨L, hL⟩ := hf
  refine ⟨L.map (waveDerivativeTerm j), fun x => ?_⟩
  change coordinateDeriv j f x =
    ((L.map (waveDerivativeTerm j)).map (fun p => p.2 * mFourier p.1 x)).sum
  unfold coordinateDeriv
  have he : (fun t : ℝ => f (x + coordinateShift j t)) =
      fun t => (L.map (fun p => p.2 * mFourier p.1 (x + coordinateShift j t))).sum :=
    funext fun t => hL (x + coordinateShift j t)
  rw [he, (waveList_hasDerivAt L x j).deriv, List.map_map]
  rfl

end FiniteComplexFourier

theorem normSquared_finiteRealFourier {P : Cell → ℂ} (hP : FiniteComplexFourier P) :
    FiniteRealFourier (fun x => ‖P x‖ ^ 2) := by
  change FiniteComplexFourier (fun x => ((‖P x‖ ^ 2 : ℝ) : ℂ))
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq] using hP.mul hP.conjugate

/-- The squared modulus clears one copy of either sign of the phase. -/
theorem clear_reflected_phase_power (p : ℂ) (hp : p ≠ 0) (n : ℤ) :
    ((‖p‖ ^ 2 : ℝ) : ℂ) ^ n.natAbs * (conj p / p) ^ n =
      (if 0 ≤ n then conj p else p) ^ (2 * n.natAbs) := by
  have hc : conj p ≠ 0 := by
    intro h
    apply hp
    simpa only [map_zero, Complex.conj_conj] using congrArg (starRingEnd ℂ) h
  have hplus : (p * conj p) * (conj p / p) = (conj p) ^ 2 := by
    field_simp [hp]
  have hminus : (p * conj p) * (conj p / p)⁻¹ = p ^ 2 := by
    rw [inv_div]
    field_simp [hc]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, ite_true, Int.natAbs,
      zpow_natCast, ← mul_pow, hplus, ← pow_mul]
  | negSucc n =>
    simp only [(Int.negSucc_lt_zero n).not_ge, ite_false, Int.natAbs, zpow_negSucc,
      ← inv_pow, ← mul_pow, hminus, ← pow_mul]

theorem finite_reflected_phase_power {P : Cell → ℂ} (hP : FiniteComplexFourier P)
    (hNZ : ∀ x, P x ≠ 0) (n : ℤ) :
    FiniteComplexFourier (fun x =>
      ((‖P x‖ ^ 2 : ℝ) : ℂ) ^ n.natAbs * (conj (P x) / P x) ^ n) := by
  simp_rw [clear_reflected_phase_power _ (hNZ _)]
  by_cases h : 0 ≤ n
  · simpa only [ite_eq_left h] using hP.conjugate.pow (2 * n.natAbs)
  · simpa only [ite_eq_right h] using hP.pow (2 * n.natAbs)

/-- A reflected torus character has one additional factor, the signed
power of the phase at its axial frequency. -/
theorem graphMirror_fourier {ψ : Cell → ℝ} (hψ : TransverseFunction ψ) (P : Cell → ℂ)
    (hPhase : ∀ x, fourier 1 ((2 * ψ x : ℝ) : UnitAddCircle) = conj (P x) / P x)
    (n : Index) (x : Cell) :
    mFourier n (graphMirror ψ x) =
      mFourier (coordinateReflection 0 n) x * (conj (P x) / P x) ^ (n 0) := by
  have hx : graphMirror ψ x = coordinateReflection 0 x + coordinateShift 0 (2 * ψ x) := by
    funext i
    by_cases hi : i = 0
    · subst i
      rw [graphMirror_axial hψ]
      simp [coordinateReflection, coordinateShift]
    · rw [graphMirror_transverse ψ x hi]
      simp [coordinateReflection, coordinateShift, hi]
  have hχ : mFourier n (coordinateShift 0 (2 * ψ x)) =
      fourier (n 0) ((2 * ψ x : ℝ) : UnitAddCircle) := by
    simp only [mFourier, ContinuousMap.coe_mk, coordinateShift]
    rw [Finset.prod_eq_single 0
      (fun i _ hi => by rw [Pi.single_eq_of_ne hi, fourier_eval_zero])
      (fun h => (h (Finset.mem_univ 0)).elim), Pi.single_eq_same]
  have hp : (fourier 1 ((2 * ψ x : ℝ) : UnitAddCircle)) ^ (n 0) =
      fourier (n 0) ((2 * ψ x : ℝ) : UnitAddCircle) := by
    rw [fourier_one, fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]
  rw [hx, mFourier_eval_add, mFourier_coordinateReflection, hχ, ← hp, hPhase]

/-- A weight of degree at least the absolute axial frequency clears the
reflected character, with all unused powers remaining polynomial. -/
theorem finite_cleared_graphMirror_fourier {ψ : Cell → ℝ} (hψ : TransverseFunction ψ)
    {P : Cell → ℂ} (hP : FiniteComplexFourier P) (hNZ : ∀ x, P x ≠ 0)
    (hPhase : ∀ x, fourier 1 ((2 * ψ x : ℝ) : UnitAddCircle) = conj (P x) / P x)
    (n : Index) {M : ℕ} (hM : (n 0).natAbs ≤ M) :
    FiniteComplexFourier (fun x => ((‖P x‖ ^ 2 : ℝ) : ℂ) ^ M * mFourier n (graphMirror ψ x)) := by
  let Q (x : Cell) := ((‖P x‖ ^ 2 : ℝ) : ℂ)
  have hQ : FiniteComplexFourier Q := FiniteComplexFourier.ofReal (normSquared_finiteRealFourier hP)
  have he : (fun x => Q x ^ M * mFourier n (graphMirror ψ x)) = fun x =>
      Q x ^ (M - (n 0).natAbs) *
      (Q x ^ (n 0).natAbs * (conj (P x) / P x) ^ (n 0)) *
      mFourier (coordinateReflection 0 n) x := by
    funext x
    rw [graphMirror_fourier hψ P hPhase]
    nth_rw 1 [← Nat.sub_add_cancel hM]
    rw [pow_add]
    ring
  change FiniteComplexFourier (fun x => Q x ^ M * mFourier n (graphMirror ψ x))
  rw [he]
  exact ((hQ.pow _).mul (finite_reflected_phase_power hP hNZ (n 0))).mul
    (FiniteComplexFourier.character (coordinateReflection 0 n))

private def angularScale : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem angularScale_ne_zero : angularScale ≠ 0 := by
  unfold angularScale
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero

/-- Differentiating the cross-multiplied phase equation gives the cleared
graph derivative, with exactly one factor of the squared modulus. -/
theorem clear_graph_coordinate_derivative (P : Cell → ℂ) (g : Cell → ℝ)
    (hP : SmoothPeriodicScalar P) (hg : SmoothPeriodicScalar (fun x => (g x : ℂ)))
    (hNZ : ∀ x, P x ≠ 0)
    (hPhase : ∀ x, fourier 1 ((g x : ℝ) : UnitAddCircle) = conj (P x) / P x)
    (j : Fin 3) (x : Cell) :
    angularScale * ((‖P x‖^2 * realCoordinateDeriv j g x : ℝ) : ℂ) =
      conj (coordinateDeriv j P x) * P x - conj (P x) * coordinateDeriv j P x := by
  let z (t : ℝ) := x + coordinateShift j t
  let w (y : Cell) := fourier 1 ((g y : ℝ) : UnitAddCircle)
  have hz : z 0 = x := by simp [z]
  have hwExp (y : Cell) : w y = Complex.exp (angularScale * (g y : ℂ)) := by
    simp only [w, angularScale, fourier_coe_apply, Int.cast_one, Complex.ofReal_one, mul_one, div_one]
  have hprod (y : Cell) : w y * P y = conj (P y) := by
    exact (congrArg (fun c : ℂ => c * P y) (hPhase y)).trans (div_mul_cancel₀ _ (hNZ y))
  have hPg := hP.hasDerivAt_translate x j 0
  have hgg := hg.hasDerivAt_translate x j 0
  change HasDerivAt (fun t => P (z t)) (coordinateDeriv j P (z 0)) 0 at hPg
  change HasDerivAt (fun t => (g (z t) : ℂ)) (coordinateDeriv j (fun y => (g y : ℂ)) (z 0)) 0 at hgg
  rw [hz] at hPg hgg
  rw [coordinateDeriv_ofReal g hg j] at hgg
  have hw : HasDerivAt (fun t => w (z t))
      (angularScale * (realCoordinateDeriv j g x : ℂ) * w x) 0 := by
    simpa only [hwExp, hz, mul_comm] using (hgg.const_mul angularScale).cexp
  have h1 := hw.mul hPg
  change HasDerivAt (fun t => w (z t) * P (z t))
    (angularScale * (realCoordinateDeriv j g x : ℂ) * w x * P (z 0) +
      w (z 0) * coordinateDeriv j P x) 0 at h1
  rw [hz] at h1
  simp_rw [hprod] at h1
  have h2 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hPg
  change HasDerivAt (fun t => conj (P (z t))) (conj (coordinateDeriv j P x)) 0 at h2
  have he := h1.unique h2
  calc
    _ = angularScale * (realCoordinateDeriv j g x : ℂ) * w x * P x * P x := by
      rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← hprod]
      ring
    _ = _ := by linear_combination P x * he - coordinateDeriv j P x * hprod x

theorem cleared_graph_coordinate_derivative_finiteRealFourier (P : Cell → ℂ) (g : Cell → ℝ)
    (hP : FiniteComplexFourier P) (hPs : SmoothPeriodicScalar P)
    (hg : SmoothPeriodicScalar (fun x => (g x : ℂ))) (hNZ : ∀ x, P x ≠ 0)
    (hPhase : ∀ x, fourier 1 ((g x : ℝ) : UnitAddCircle) = conj (P x) / P x)
    (j : Fin 3) :
    FiniteRealFourier (fun x => ‖P x‖^2 * realCoordinateDeriv j g x) := by
  change FiniteComplexFourier (fun x => ((‖P x‖^2 * realCoordinateDeriv j g x : ℝ) : ℂ))
  have hD := hP.coordinateDerivative j
  have h := (FiniteComplexFourier.constant angularScale⁻¹).mul
    ((hD.conjugate.mul hP).sub (hP.conjugate.mul hD))
  have he (x : Cell) : ((‖P x‖^2 * realCoordinateDeriv j g x : ℝ) : ℂ) =
      angularScale⁻¹ *
        (conj (coordinateDeriv j P x) * P x - conj (P x) * coordinateDeriv j P x) := by
    rw [← clear_graph_coordinate_derivative P g hPs hg hNZ hPhase j x, ← mul_assoc,
      inv_mul_cancel₀ angularScale_ne_zero, one_mul]
  simpa only [he] using h

/-- A weighted seed entry after reflection has finite Fourier support. The
cutoff controls both signs of every stored frequency in the seed. -/
theorem finite_cleared_graphMirror_seed {ψ : Cell → ℝ} (hψ : TransverseFunction ψ)
    {P : Cell → ℂ} (hP : FiniteComplexFourier P) (hNZ : ∀ x, P x ≠ 0)
    (hPhase : ∀ x, fourier 1 ((2 * ψ x : ℝ) : UnitAddCircle) = conj (P x) / P x)
    (A : TrigTensor) {M : ℕ} (hM : ∀ n ∈ A.frequencies, (n 0).natAbs ≤ M)
    (i j : Fin 3) :
    FiniteRealFourier (fun x => (‖P x‖ ^ 2)^M * A.field (graphMirror ψ x) i j) := by
  change FiniteComplexFourier
    (fun x => (((‖P x‖ ^ 2)^M * A.field (graphMirror ψ x) i j : ℝ) : ℂ))
  let Q (x : Cell) := ((‖P x‖ ^ 2 : ℝ) : ℂ)
  have hQ : FiniteComplexFourier Q := FiniteComplexFourier.ofReal (normSquared_finiteRealFourier hP)
  have hm (n : Index) (hn : n ∈ A.frequencies) :
      FiniteComplexFourier (fun x =>
        A.amplitude n i j * (Q x^M * mFourier n (graphMirror ψ x)) +
          conj (A.amplitude n i j) * (Q x^M * mFourier (-n) (graphMirror ψ x))) :=
    ((FiniteComplexFourier.constant _).mul
      (finite_cleared_graphMirror_fourier hψ hP hNZ hPhase n (hM n hn))).add
      ((FiniteComplexFourier.constant _).mul
        (finite_cleared_graphMirror_fourier hψ hP hNZ hPhase (-n)
          (by simpa only [Pi.neg_apply, Int.natAbs_neg] using hM n hn)))
  have h := ((hQ.pow M).mul (FiniteComplexFourier.constant (A.background i j : ℂ))).add
    (FiniteComplexFourier.finset_sum A.frequencies _ hm)
  have he (x : Cell) : (((‖P x‖^2)^M * A.field (graphMirror ψ x) i j : ℝ) : ℂ) =
      Q x^M * (A.background i j : ℂ) + ∑ n ∈ A.frequencies,
        (A.amplitude n i j * (Q x^M * mFourier n (graphMirror ψ x)) +
          conj (A.amplitude n i j) * (Q x^M * mFourier (-n) (graphMirror ψ x))) := by
    have hf := A.field_mul_mode i j 0 (graphMirror ψ x)
    simp only [mFourier_zero, ContinuousMap.one_apply, mul_one, add_zero] at hf
    rw [Complex.ofReal_mul, Complex.ofReal_pow, hf, mul_add, Finset.mul_sum]
    change _ + _ = _
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    ring
  simpa only [he] using h

end PeriodicAcoustic.Class97
