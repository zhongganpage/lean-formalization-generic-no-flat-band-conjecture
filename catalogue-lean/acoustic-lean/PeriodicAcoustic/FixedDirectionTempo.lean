import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! Exact fast average of the four-mode literal winding clock, and the
individual strip costs of its carried Fourier tags. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace PeriodicAcoustic

private def tempoAngle (n : ℤ) (q s : ℝ) : ℝ := 2*Real.pi*(n : ℝ)*s+q

private def tempoCos (n : ℤ) (q s : ℝ) : ℝ := Real.cos (tempoAngle n q s)

private def tempoSin (n : ℤ) (q s : ℝ) : ℝ := Real.sin (tempoAngle n q s)

private theorem tempoCos_continuous (n : ℤ) (q : ℝ) : Continuous (tempoCos n q) := by
  unfold tempoCos tempoAngle
  fun_prop

private theorem tempoSin_continuous (n : ℤ) (q : ℝ) : Continuous (tempoSin n q) := by
  unfold tempoSin tempoAngle
  fun_prop

private theorem integral_tempoCos_zero {n : ℤ} (hn : n ≠ 0) (q : ℝ) :
    (∫ s in (0 : ℝ)..1, tempoCos n q s) = 0 := by
  let a : ℝ := 2*Real.pi*(n : ℝ)
  have ha : a ≠ 0 := mul_ne_zero (by positivity) (by exact_mod_cast hn)
  have h (s : ℝ) : HasDerivAt (fun x => Real.sin (a*x+q) / a) (tempoCos n q s) s := by
    have hd := (((hasDerivAt_id s).const_mul a).add_const q).sin.div_const a
    simpa [tempoCos,tempoAngle,a,ha] using hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    ((tempoCos_continuous n q).intervalIntegrable _ _)]
  simp only [mul_one,mul_zero,zero_add]
  rw [show a+q=q+(n : ℝ)*(2*Real.pi) by dsimp [a]; ring, Real.sin_add_int_mul_two_pi,sub_self]

private theorem integral_tempoSin_zero {n : ℤ} (hn : n ≠ 0) (q : ℝ) :
    (∫ s in (0 : ℝ)..1, tempoSin n q s) = 0 := by
  let a : ℝ := 2*Real.pi*(n : ℝ)
  have ha : a ≠ 0 := mul_ne_zero (by positivity) (by exact_mod_cast hn)
  have h (s : ℝ) : HasDerivAt (fun x => -Real.cos (a*x+q) / a) (tempoSin n q s) s := by
    have hd := ((((hasDerivAt_id s).const_mul a).add_const q).cos.neg).div_const a
    simpa [tempoSin,tempoAngle,a,ha] using hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    ((tempoSin_continuous n q).intervalIntegrable _ _)]
  simp only [mul_one,mul_zero,zero_add]
  rw [show a+q=q+(n : ℝ)*(2*Real.pi) by dsimp [a]; ring, Real.cos_add_int_mul_two_pi,sub_self]

private theorem tempoCos_mul_tempoCos (n m : ℤ) (q r s : ℝ) :
    tempoCos n q s * tempoCos m r s = (1/2)*(tempoCos (n+m) (q+r) s + tempoCos (n-m) (q-r) s) := by
  have hplus : tempoAngle (n+m) (q+r) s = tempoAngle n q s + tempoAngle m r s := by
    simp only [tempoAngle,Int.cast_add]; ring
  have hminus : tempoAngle (n-m) (q-r) s = tempoAngle n q s - tempoAngle m r s := by
    simp only [tempoAngle,Int.cast_sub]; ring
  simp only [tempoCos,hplus,hminus,Real.cos_add,Real.cos_sub]
  ring

private theorem tempoSin_mul_tempoCos (n m : ℤ) (q r s : ℝ) :
    tempoSin n q s * tempoCos m r s = (1/2)*(tempoSin (n+m) (q+r) s + tempoSin (n-m) (q-r) s) := by
  have hplus : tempoAngle (n+m) (q+r) s = tempoAngle n q s + tempoAngle m r s := by
    simp only [tempoAngle,Int.cast_add]; ring
  have hminus : tempoAngle (n-m) (q-r) s = tempoAngle n q s - tempoAngle m r s := by
    simp only [tempoAngle,Int.cast_sub]; ring
  simp only [tempoSin,tempoCos,hplus,hminus,Real.sin_add,Real.sin_sub]
  ring

private theorem integral_tempoCos_pair {ι : Type*} [DecidableEq ι]
    (n : ι → ℤ) (q : ι → ℝ) (hn : ∀ j, 0 < n j) (hN : Function.Injective n) (i j : ι) :
    (∫ s in (0 : ℝ)..1, tempoCos (n i) (q i) s * tempoCos (n j) (q j) s) =
      if i = j then 1/2 else 0 := by
  simp_rw [tempoCos_mul_tempoCos]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((tempoCos_continuous _ _).intervalIntegrable _ _) ((tempoCos_continuous _ _).intervalIntegrable _ _),
    integral_tempoCos_zero (by have := hn i; have := hn j; omega)]
  by_cases h : i = j
  · subst j
    simp [tempoCos,tempoAngle]
  · rw [integral_tempoCos_zero (sub_ne_zero.mpr (fun e => h (hN e))), add_zero,mul_zero,ite_eq_right h]

private theorem integral_tempoSinCos_pair {ι : Type*} [DecidableEq ι]
    (n : ι → ℤ) (q : ι → ℝ) (hn : ∀ j, 0 < n j) (hN : Function.Injective n) (i j : ι) :
    (∫ s in (0 : ℝ)..1, tempoSin (n i) (q i) s * tempoCos (n j) (q j) s) = 0 := by
  simp_rw [tempoSin_mul_tempoCos]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((tempoSin_continuous _ _).intervalIntegrable _ _) ((tempoSin_continuous _ _).intervalIntegrable _ _),
    integral_tempoSin_zero (by have := hn i; have := hn j; omega)]
  by_cases h : i = j
  · subst j
    simp [tempoSin,tempoAngle]
  · rw [integral_tempoSin_zero (sub_ne_zero.mpr (fun e => h (hN e))),add_zero,mul_zero]

private theorem winding_clock_averaging {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℤ) (q a b c : ι → ℝ) (hn : ∀ j, 0 < n j) (hN : Function.Injective n) :
    (∫ s in (0 : ℝ)..1,
        (∑ j, (b j*tempoSin (n j) (q j) s+c j*tempoCos (n j) (q j) s)) *
          (1+∑ j, a j*tempoCos (n j) (q j) s)) = ∑ j, a j*c j/2 := by
  let P (s : ℝ) := 1+∑ j, a j*tempoCos (n j) (q j) s
  let Q (j : ι) (s : ℝ) := b j*tempoSin (n j) (q j) s+c j*tempoCos (n j) (q j) s
  have hC (j : ι) : Continuous (tempoCos (n j) (q j)) := by unfold tempoCos tempoAngle; fun_prop
  have hS (j : ι) : Continuous (tempoSin (n j) (q j)) := by unfold tempoSin tempoAngle; fun_prop
  have hP : Continuous P := by unfold P; fun_prop
  have hQ (j : ι) : Continuous (Q j) := by unfold Q; fun_prop
  change (∫ s in (0 : ℝ)..1, (∑ j, Q j s) * P s) = _
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (f := fun j s => Q j s * P s)
    (fun j _ => ((hQ j).mul hP).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j _
  change (∫ s in (0 : ℝ)..1, Q j s * (1+∑ l, a l*tempoCos (n l) (q l) s)) = _
  simp_rw [mul_add,mul_one,Finset.mul_sum]
  have hRow (l : ι) : Continuous (fun s => Q j s * (a l*tempoCos (n l) (q l) s)) := by fun_prop
  rw [intervalIntegral.integral_add ((hQ j).intervalIntegrable _ _)
    ((continuous_finsetSum _ fun l _ => hRow l).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := fun l s => Q j s * (a l*tempoCos (n l) (q l) s))
      (fun l _ => (hRow l).intervalIntegrable _ _)]
  have hbase : (∫ s in (0 : ℝ)..1, Q j s) = 0 := by
    change (∫ s in (0 : ℝ)..1, b j*tempoSin (n j) (q j) s+c j*tempoCos (n j) (q j) s) = _
    rw [intervalIntegral.integral_add ((hS j).const_mul _ |>.intervalIntegrable _ _)
      ((hC j).const_mul _ |>.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_tempoSin_zero (hn j).ne',
      integral_tempoCos_zero (hn j).ne',mul_zero,mul_zero,add_zero]
  rw [hbase,zero_add]
  have hInt (l : ι) : (∫ s in (0 : ℝ)..1, Q j s * (a l*tempoCos (n l) (q l) s)) =
      if j = l then a l*c j/2 else 0 := by
    let Fs := fun s => tempoSin (n j) (q j) s*tempoCos (n l) (q l) s
    let Fc := fun s => tempoCos (n j) (q j) s*tempoCos (n l) (q l) s
    calc
      _ = ∫ s in (0 : ℝ)..1, (a l*b j)*Fs s+(a l*c j)*Fc s := by
        congr 1
        funext s
        simp only [Q,Fs,Fc]
        ring
      _ = _ := by
        have hFs : Continuous Fs := (hS j).mul (hC l)
        have hFc : Continuous Fc := (hC j).mul (hC l)
        rw [intervalIntegral.integral_add (f := fun s => (a l*b j)*Fs s) (g := fun s => (a l*c j)*Fc s)
          ((hFs.const_mul _).intervalIntegrable _ _) ((hFc.const_mul _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
        simp only [Fs,Fc,integral_tempoSinCos_pair n q hn hN,integral_tempoCos_pair n q hn hN,mul_zero,zero_add]
        split <;> ring
  simp_rw [hInt]
  simp

abbrev WindingTempoSlot := Fin 2 × Bool

def windingTempoSign (σ : Bool) : ℝ := if σ then 1 else -1

def windingTempoAmplitude (n : WindingTempoSlot → ℤ) (m : Fin 2 → ℝ) (j : WindingTempoSlot) : ℝ :=
  Real.sqrt ((n j : ℝ)/2) * (1+windingTempoSign j.2*m j.1)

def literalWindingTempoLift (n : WindingTempoSlot → ℤ) (m : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (K s : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  s + ∑ j, (windingTempoAmplitude n (m y) j/(Real.sqrt K* (2*Real.pi*(n j : ℝ)))) *
    tempoSin (n j) (2*Real.pi*windingTempoSign j.2*K*y j.1) s

def literalWindingTempoFactor (n : WindingTempoSlot → ℤ) (m : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (K s : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  1+∑ j, (windingTempoAmplitude n (m y) j/Real.sqrt K) *
    tempoCos (n j) (2*Real.pi*windingTempoSign j.2*K*y j.1) s

theorem literalWindingTempoLift_temporal_derivative (n : WindingTempoSlot → ℤ)
    (hn : ∀ j, 0 < n j) (m : (Fin 2 → ℝ) → Fin 2 → ℝ) (K s : ℝ) (hK : 0 < K) (y : Fin 2 → ℝ) :
    HasDerivAt (fun t => literalWindingTempoLift n m K t y) (literalWindingTempoFactor n m K s y) s := by
  let γ := windingTempoAmplitude n (m y)
  let q (j : WindingTempoSlot) := 2*Real.pi*windingTempoSign j.2*K*y j.1
  have h (j : WindingTempoSlot) : HasDerivAt
      (fun t => γ j/(Real.sqrt K*(2*Real.pi*(n j : ℝ))) * tempoSin (n j) (q j) t)
      (γ j/Real.sqrt K*tempoCos (n j) (q j) s) s := by
    have ha : (2*Real.pi*(n j : ℝ)) ≠ 0 := mul_ne_zero (by positivity) (by exact_mod_cast (hn j).ne')
    have hp : HasDerivAt (tempoSin (n j) (q j))
        (tempoCos (n j) (q j) s * (2*Real.pi*(n j : ℝ))) s := by
      change HasDerivAt (fun t => Real.sin (tempoAngle (n j) (q j) t))
        (tempoCos (n j) (q j) s * (2*Real.pi*(n j : ℝ))) s
      simpa only [tempoCos,tempoAngle,id_eq,mul_one] using
        (((hasDerivAt_id s).const_mul (2*Real.pi*(n j : ℝ))).add_const (q j)).sin
    have he : (γ j/(Real.sqrt K*(2*Real.pi*(n j : ℝ)))) *
          (tempoCos (n j) (q j) s * (2*Real.pi*(n j : ℝ))) =
        γ j/Real.sqrt K * tempoCos (n j) (q j) s := by
      have hn' : (n j : ℝ) ≠ 0 := by exact_mod_cast (hn j).ne'
      field_simp [ha,hn',(Real.sqrt_pos.2 hK).ne']
    exact he ▸ hp.const_mul _
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => h j)
  exact (hasDerivAt_id s).add hSum

theorem literalWindingTempoFactor_average (n : WindingTempoSlot → ℤ) (hn : ∀ j, 0 < n j)
    (m : (Fin 2 → ℝ) → Fin 2 → ℝ) (K : ℝ) (y : Fin 2 → ℝ) :
    (∫ s in (0 : ℝ)..1, literalWindingTempoFactor n m K s y) = 1 := by
  unfold literalWindingTempoFactor
  let A (j : WindingTempoSlot) := windingTempoAmplitude n (m y) j/Real.sqrt K
  let q (j : WindingTempoSlot) := 2*Real.pi*windingTempoSign j.2*K*y j.1
  have hcont (j : WindingTempoSlot) : Continuous (fun s => A j*tempoCos (n j) (q j) s) :=
    (tempoCos_continuous _ _).const_mul _
  change (∫ s in (0 : ℝ)..1, 1+∑ j, A j*tempoCos (n j) (q j) s) = 1
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    ((continuous_finsetSum _ fun j _ => hcont j).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun j _ => (hcont j).intervalIntegrable _ _)]
  have hz (j : WindingTempoSlot) : (∫ s in (0 : ℝ)..1, tempoCos (n j) (q j) s) = 0 :=
    integral_tempoCos_zero (hn j).ne' _
  simp_rw [intervalIntegral.integral_const_mul,hz]
  simp

theorem literalWindingTempoFactor_pos (n : WindingTempoSlot → ℤ)
    (m : (Fin 2 → ℝ) → Fin 2 → ℝ) (K s : ℝ) (y : Fin 2 → ℝ)
    (hK : (∑ j, |windingTempoAmplitude n (m y) j|) < Real.sqrt K) :
    0 < literalWindingTempoFactor n m K s y := by
  let γ := windingTempoAmplitude n (m y)
  let q (j : WindingTempoSlot) := 2*Real.pi*windingTempoSign j.2*K*y j.1
  let T := ∑ j, (γ j/Real.sqrt K)*tempoCos (n j) (q j) s
  have hnonneg : 0 ≤ ∑ j, |γ j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hpos : 0 < Real.sqrt K := hnonneg.trans_lt hK
  have hT : |T| ≤ (∑ j, |γ j|)/Real.sqrt K := by
    change |∑ j, (γ j/Real.sqrt K)*tempoCos (n j) (q j) s| ≤ _
    have h := norm_sum_le (s := Finset.univ) (fun j => (γ j/Real.sqrt K)*tempoCos (n j) (q j) s)
    simp only [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_div,abs_of_pos hpos]
    exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hpos.le) (Real.abs_cos_le_one _)
  have h := hT.trans_lt ((div_lt_one hpos).mpr hK)
  change 0 < 1+T
  linarith only [(abs_lt.mp h).1]

private def literalWindingTempoAngularValue (n : WindingTempoSlot → ℤ) (m : Fin 2 → ℝ)
    (dm : Fin 2 → ℝ) (K s : ℝ) (y : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  ∑ j, (Real.sqrt ((n j : ℝ)/2)*windingTempoSign j.2*dm j.1 /
      (Real.sqrt K*(2*Real.pi*(n j : ℝ))) *
        tempoSin (n j) (2*Real.pi*windingTempoSign j.2*K*y j.1) s +
    (if j.1=i then windingTempoSign j.2*K*windingTempoAmplitude n m j /
      (Real.sqrt K*(n j : ℝ)) else 0) * tempoCos (n j) (2*Real.pi*windingTempoSign j.2*K*y j.1) s)

private theorem literalWindingTempoLift_angular_derivative (n : WindingTempoSlot → ℤ)
    (hn : ∀ j, 0 < n j) (m : (Fin 2 → ℝ) → Fin 2 → ℝ) (K s : ℝ) (hK : 0 < K)
    (y : Fin 2 → ℝ) (i : Fin 2) (dm : Fin 2 → ℝ)
    (hm : ∀ l : Fin 2, HasDerivAt (fun t => m (Function.update y i t) l) (dm l) (y i)) :
    HasDerivAt (fun t => literalWindingTempoLift n m K s (Function.update y i t))
      (literalWindingTempoAngularValue n (m y) dm K s y i) (y i) := by
  let term (j : WindingTempoSlot) (t : ℝ) :=
    (windingTempoAmplitude n (m (Function.update y i t)) j/(Real.sqrt K*(2*Real.pi*(n j : ℝ)))) *
      tempoSin (n j) (2*Real.pi*windingTempoSign j.2*K*(Function.update y i t) j.1) s
  let termDeriv (j : WindingTempoSlot) :=
    Real.sqrt ((n j : ℝ)/2)*windingTempoSign j.2*dm j.1/(Real.sqrt K*(2*Real.pi*(n j : ℝ))) *
      tempoSin (n j) (2*Real.pi*windingTempoSign j.2*K*y j.1) s +
        (if j.1=i then windingTempoSign j.2*K*windingTempoAmplitude n (m y) j /
          (Real.sqrt K*(n j : ℝ)) else 0) * tempoCos (n j) (2*Real.pi*windingTempoSign j.2*K*y j.1) s
  have hd (j : WindingTempoSlot) : HasDerivAt (term j) (termDeriv j) (y i) := by
    let ω := 2*Real.pi*windingTempoSign j.2*K
    let z := 2*Real.pi*(n j : ℝ)*s
    let H := Real.sqrt K*(2*Real.pi*(n j : ℝ))
    let f (t : ℝ) := ω*(Function.update y i t) j.1
    have hf : HasDerivAt f (if j.1=i then ω else 0) (y i) := by
      by_cases hj : j.1=i
      · simpa [f,hj] using (hasDerivAt_id (y i)).const_mul ω
      · simpa [f,hj,Function.update_of_ne hj] using hasDerivAt_const (y i) (ω*y j.1)
    have hsin := (hf.const_add z).sin
    have hγ := (((hm j.1).const_mul (windingTempoSign j.2)).const_add 1).const_mul (Real.sqrt ((n j : ℝ)/2))
    have h := (hγ.div_const H).mul hsin
    have hval : Function.update y i (y i) = y := Function.update_eq_self ..
    have hn' : (n j : ℝ) ≠ 0 := by exact_mod_cast (hn j).ne'
    have hvalue : (Real.sqrt ((n j : ℝ)/2)*(windingTempoSign j.2*dm j.1)/H) *
          Real.sin (z+f (y i)) +
        (Real.sqrt ((n j : ℝ)/2)*(1+windingTempoSign j.2*m (Function.update y i (y i)) j.1)/H) *
          (Real.cos (z+f (y i))*(if j.1=i then ω else 0)) = termDeriv j := by
      rw [hval]
      simp only [termDeriv,tempoSin,tempoCos,tempoAngle,f,hval,z,ω,H,windingTempoAmplitude]
      by_cases hj : j.1=i
      · rw [ite_eq_left hj,ite_eq_left hj]
        field_simp [(Real.sqrt_pos.2 hK).ne',Real.pi_ne_zero,hn']
      · simp [hj,mul_assoc]
    exact hvalue ▸ h
  simpa only [literalWindingTempoLift,literalWindingTempoAngularValue,term,termDeriv] using
    (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)).const_add s

/-- Exact physical angular mean in the literal four-temporal-mode
winding clock. The independent winding phases remain arbitrary, and
every contribution from angular amplitude derivatives has zero mean. -/
theorem windingTempo_exact_physical_mean (n : WindingTempoSlot → ℤ) (q der : WindingTempoSlot → ℝ)
    (hn : ∀ j, 0 < n j) (hN : Function.Injective n) (m : Fin 2 → ℝ) (K : ℝ) (hK : 0 < K)
    (i : Fin 2) :
    let γ := windingTempoAmplitude n m
    let p := fun s => 1+∑ j, (γ j/Real.sqrt K)*tempoCos (n j) (q j) s
    let gradient := fun s => ∑ j, (der j*tempoSin (n j) (q j) s +
      (if j.1=i then windingTempoSign j.2*K*γ j/(Real.sqrt K*(n j : ℝ)) else 0) *
        tempoCos (n j) (q j) s)
    (∫ s in (0 : ℝ)..1, gradient s*p s) = m i := by
  let γ := windingTempoAmplitude n m
  let a (j : WindingTempoSlot) := γ j/Real.sqrt K
  let c (j : WindingTempoSlot) := if j.1=i then windingTempoSign j.2*K*γ j/(Real.sqrt K*(n j : ℝ)) else 0
  have h := winding_clock_averaging n q a der c hn hN
  change (∫ s in (0 : ℝ)..1,
      (∑ j, (der j*tempoSin (n j) (q j) s+c j*tempoCos (n j) (q j) s)) *
      (1+∑ j, a j*tempoCos (n j) (q j) s)) = _
  rw [h]
  have hterm (j : WindingTempoSlot) : a j*c j/2 =
      if j.1=i then windingTempoSign j.2*(1+windingTempoSign j.2*m i)^2/4 else 0 := by
    by_cases hj : j.1=i
    · have hn' : 0 < (n j : ℝ) := by exact_mod_cast hn j
      have hγ : γ j^2 = ((n j : ℝ)/2)*(1+windingTempoSign j.2*m i)^2 := by
        change (Real.sqrt ((n j : ℝ)/2)*(1+windingTempoSign j.2*m j.1))^2 = _
        rw [mul_pow,Real.sq_sqrt (by positivity),hj]
      change γ j/Real.sqrt K * (if j.1=i then windingTempoSign j.2*K*γ j/(Real.sqrt K*(n j : ℝ)) else 0)/2 = _
      rw [ite_eq_left hj,ite_eq_left hj]
      calc
        _ = windingTempoSign j.2*γ j^2/(2*(n j : ℝ)) := by
          let κ := Real.sqrt K
          change γ j/κ * (windingTempoSign j.2*K*γ j/(κ*(n j : ℝ)))/2 = _
          rw [show K = κ^2 from (Real.sq_sqrt hK.le).symm]
          have hκ : κ ≠ 0 := (Real.sqrt_pos.2 hK).ne'
          field_simp [hκ,hn'.ne']
        _ = _ := by rw [hγ]; field_simp [hn'.ne']; ring
    · simp [a,c,hj]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  simp [windingTempoSign]
  ring

/-- In the literal clock it is the actual angular derivative that
produces the prescribed mean, with no re-marking or high-frequency term
in the output mean. -/
theorem literalWindingTempo_physical_mean (n : WindingTempoSlot → ℤ) (hn : ∀ j, 0 < n j)
    (hN : Function.Injective n) (m : (Fin 2 → ℝ) → Fin 2 → ℝ) (K : ℝ) (hK : 0 < K)
    (y : Fin 2 → ℝ) (i : Fin 2) (dm : Fin 2 → ℝ)
    (hm : ∀ l : Fin 2, HasDerivAt (fun t => m (Function.update y i t) l) (dm l) (y i)) :
    (∫ s in (0 : ℝ)..1,
      deriv (fun t => literalWindingTempoLift n m K s (Function.update y i t)) (y i) *
        literalWindingTempoFactor n m K s y) = m y i := by
  have hd (s : ℝ) := (literalWindingTempoLift_angular_derivative n hn m K s hK y i dm hm).deriv
  simp_rw [hd]
  exact windingTempo_exact_physical_mean n
    (fun j => 2*Real.pi*windingTempoSign j.2*K*y j.1)
    (fun j => Real.sqrt ((n j : ℝ)/2)*windingTempoSign j.2*dm j.1/(Real.sqrt K*(2*Real.pi*(n j : ℝ))))
    hn hN (m y) K hK i

/-- The marked mean used in the fixed-direction example. The angular
frequencies are the original unit coordinate vectors. -/
def fixedDirectionLiteralMean (B : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![B*Real.cos (2*Real.pi*y 1), B*Real.cos (2*Real.pi*y 0)]

theorem fixedDirectionLiteralMean_longitudinal_average (B x : ℝ) :
    (∫ z in (0 : ℝ)..1, fixedDirectionLiteralMean B ![x,z] 1) = B*Real.cos (2*Real.pi*x) := by
  simp [fixedDirectionLiteralMean]

theorem fixedDirectionLiteralMean_longitudinal_average_not_constant {B : ℝ} (hB : B ≠ 0) :
    ¬ ∃ c : ℝ, ∀ x : ℝ, (∫ z in (0 : ℝ)..1, fixedDirectionLiteralMean B ![x,z] 1) = c := by
  rintro ⟨c,h⟩
  have h₀ := h 0
  have h₁ := h (1/2)
  rw [fixedDirectionLiteralMean_longitudinal_average,mul_zero,Real.cos_zero,mul_one] at h₀
  rw [fixedDirectionLiteralMean_longitudinal_average,show 2*Real.pi*(1/2)=Real.pi by ring,
    Real.cos_pi,mul_neg_one] at h₁
  exact hB (by linarith only [h₀,h₁])

theorem fixedDirectionLiteralMean_curl (B x z : ℝ) :
    deriv (fun t => fixedDirectionLiteralMean B ![t,z] 1) x -
      deriv (fun t => fixedDirectionLiteralMean B ![x,t] 0) z =
        2*Real.pi*B*(Real.sin (2*Real.pi*z)-Real.sin (2*Real.pi*x)) := by
  have h (s : ℝ) : HasDerivAt (fun t => B*Real.cos (2*Real.pi*t))
      (B*(-Real.sin (2*Real.pi*s)*(2*Real.pi))) s := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id s).const_mul (2*Real.pi)).cos).const_mul B
  simp only [fixedDirectionLiteralMean,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [(h x).deriv,(h z).deriv]
  ring

private def fixedDirectionLiteralTempoFrequencies (j : WindingTempoSlot) : ℤ :=
  2*(j.1.val : ℤ)+(if j.2 then 2 else 1)

private theorem fixedDirectionLiteralTempoFrequencies_pos : ∀ j, 0 < fixedDirectionLiteralTempoFrequencies j := by
  decide

private theorem fixedDirectionLiteralTempoFrequencies_injective : Function.Injective fixedDirectionLiteralTempoFrequencies := by
  decide

/-- The fixed-marking example is realized by a positive literal clock
with four distinct temporal frequencies and integer winding. The
physical mean retains the original two unit angular frequencies. -/
theorem fixedDirectionLiteralMean_realized (B : ℝ) :
    ∃ K : ℕ, (0 : ℝ) < K ∧ ∀ y : Fin 2 → ℝ,
      let n := fixedDirectionLiteralTempoFrequencies
      let m := fixedDirectionLiteralMean B
      let p := fun s => literalWindingTempoFactor n m K s y
      (∀ s : ℝ, 0 < p s) ∧ (∫ s in (0 : ℝ)..1, p s) = 1 ∧
        ∀ i : Fin 2, (∫ s in (0 : ℝ)..1,
          deriv (fun t => literalWindingTempoLift n m K s (Function.update y i t)) (y i) * p s) = m y i := by
  let n := fixedDirectionLiteralTempoFrequencies
  let m := fixedDirectionLiteralMean B
  let E := ∑ j : WindingTempoSlot, Real.sqrt ((n j : ℝ)/2)*(1+|B|)
  obtain ⟨K,hK⟩ := exists_nat_gt (E^2)
  have hK' : 0 < (K : ℝ) := (sq_nonneg E).trans_lt hK
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => by positivity
  have hEK : E < Real.sqrt K := by
    simpa only [Real.sqrt_sq hE] using Real.sqrt_lt_sqrt (sq_nonneg E) hK
  refine ⟨K,hK',fun y => ⟨?_,literalWindingTempoFactor_average n
    fixedDirectionLiteralTempoFrequencies_pos m K y,?_⟩⟩
  · intro s
    apply literalWindingTempoFactor_pos
    refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ => ?_) hEK
    have hm : |m y j.1| ≤ |B| := by
      rcases j with ⟨j,σ⟩
      fin_cases j <;> simp [m,fixedDirectionLiteralMean,abs_mul] <;>
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hsign : |windingTempoSign j.2| = 1 := by cases j.2 <;> simp [windingTempoSign]
    rw [windingTempoAmplitude,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    refine (abs_add_le _ _).trans ?_
    simpa only [abs_one,abs_mul,hsign,one_mul] using add_le_add (le_refl (1 : ℝ)) hm
  · intro i
    apply literalWindingTempo_physical_mean n fixedDirectionLiteralTempoFrequencies_pos
      fixedDirectionLiteralTempoFrequencies_injective m K hK' y i
      (fun l => deriv (fun t => m (Function.update y i t) l) (y i))
    intro l
    apply DifferentiableAt.hasDerivAt
    fin_cases i <;> fin_cases l <;> simp [m,fixedDirectionLiteralMean,Function.update] <;> fun_prop

/-- A finite budget for the weak generators spends distinct widths on the
two fast tags. The native longitudinal loss is proportional to N/R. -/
theorem fixedDirection_separate_strip_cost (R N C S : ℝ) (hR : 0 < R) (hN : 0 ≤ N)
    (hS : S ≤ C/R) (jS jZ : ℤ) :
    S*(R*|(jS : ℝ)|+N*|(jZ : ℝ)|) ≤ C*|(jS : ℝ)|+(C*(N/R))*|(jZ : ℝ)| := by
  have h := mul_le_mul_of_nonneg_right hS (add_nonneg (mul_nonneg hR.le (abs_nonneg (jS : ℝ)))
    (mul_nonneg hN (abs_nonneg (jZ : ℝ))))
  refine h.trans_eq ?_
  field_simp [hR.ne']

theorem fixedDirection_native_strip_preserved (R N C S δ : ℝ) (hR : 0 < R)
    (hN : 0 ≤ N) (hC : 0 ≤ C) (hS : S ≤ C/R)
    (hRatio : N/R < δ/(C+1)) : S*N < δ := by
  have h := mul_le_mul_of_nonneg_right hS hN
  have hR' : C+1 > 0 := by positivity
  have hz := (lt_div_iff₀ hR').mp hRatio
  have hp : 0 ≤ N/R := div_nonneg hN hR.le
  have hprod : C/R*N = C*(N/R) := by ring
  rw [hprod] at h
  nlinarith only [h,hz,hp]

/-- A per-tag Lie amplification bound is absorbed in separate temporal
and longitudinal Fourier widths, without changing any of the tags. -/
theorem fixedDirection_transport_weighted_tags {ι E : Type*} [SeminormedAddCommGroup E]
    (F : Finset ι) (u v : ι → E) (jS jZ : ι → ℤ) (R N C S W Z : ℝ)
    (hR : 0 < R) (hN : 0 ≤ N) (hS : S ≤ C/R)
    (hTag : ∀ j ∈ F, ‖v j‖ ≤ Real.exp (S*(R*|(jS j : ℝ)|+N*|(jZ j : ℝ)|))*‖u j‖) :
    (∑ j ∈ F, Real.exp ((W-C)*|(jS j : ℝ)| + (Z-C*(N/R))*|(jZ j : ℝ)|) * ‖v j‖) ≤
      ∑ j ∈ F, Real.exp (W*|(jS j : ℝ)| + Z*|(jZ j : ℝ)|) * ‖u j‖ := by
  apply Finset.sum_le_sum
  intro j hj
  have h := fixedDirection_separate_strip_cost R N C S hR hN hS (jS j) (jZ j)
  refine (mul_le_mul_of_nonneg_left (hTag j hj) (Real.exp_nonneg _)).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith only [h]

end PeriodicAcoustic
