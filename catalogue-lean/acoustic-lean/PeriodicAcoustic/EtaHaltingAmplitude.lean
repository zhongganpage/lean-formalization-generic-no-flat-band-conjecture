import PeriodicAcoustic.EtaComputableExceptions
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Computability.Halting
import Mathlib.Algebra.Order.Floor.Semifield

/-! Class 120's ternary encoding of halting. The gap between successive
possible prefixes gives a one-query digit extraction algorithm. -/

noncomputable section

open scoped BigOperators
open Encodable

namespace PeriodicAcoustic.Inertia.R159

private def bit (b : Bool) : ℕ := if b then 1 else 0

private theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> decide

private def bitDigits (b : ℕ → Bool) (n : ℕ) : Fin 3 :=
  ⟨bit (b n), (bit_le_one (b n)).trans_lt (by decide)⟩

private def ternaryValue (b : ℕ → Bool) : ℝ := Real.ofDigits (bitDigits b)

private theorem ternaryValue_nonneg (b : ℕ → Bool) : 0 ≤ ternaryValue b := Real.ofDigits_nonneg _

private theorem ternaryValue_le_half (b : ℕ → Bool) : ternaryValue b ≤ 1/2 := by
  let g (n : ℕ) : ℝ := (1/3) * (1/3)^n
  have hg : Summable g := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h : ternaryValue b ≤ ∑' n, g n :=
    Real.summable_ofDigitsTerm.tsum_le_tsum (g := g) (fun n => ?_) hg
  · have hgeom : (∑' n, g n) = 1/2 := by
      simp only [g,tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/3 : ℝ))
        (by norm_num : (1/3 : ℝ) < 1)]
      norm_num
    exact h.trans_eq hgeom
  · have hb : (bit (b n) : ℝ) ≤ 1 := by exact_mod_cast bit_le_one (b n)
    change (bit (b n) : ℝ) * ((3 : ℝ)^(n+1))⁻¹ ≤ (1/3) * (1/3)^n
    rw [← inv_pow, pow_succ']
    simp only [one_div]
    exact mul_le_of_le_one_left (by positivity) hb

private def prefixValue (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => 3*prefixValue b n + bit (b n)

private theorem ternaryValue_step (b : ℕ → Bool) :
    3 * ternaryValue b = (bit (b 0) : ℝ) + ternaryValue (fun j => b (j+1)) := by
  rw [ternaryValue,Real.ofDigits_eq_sum_add_ofDigits _ 1,Finset.sum_range_one]
  change 3 * ((bit (b 0) : ℝ) * ((3 : ℝ)^(0+1))⁻¹ + ((3 : ℝ)^1)⁻¹ *
    ternaryValue (fun j => b (j+1))) = _
  ring

private theorem scaled_ternaryValue (b : ℕ → Bool) (n : ℕ) :
    (3 : ℝ)^n * ternaryValue b = (prefixValue b n : ℝ) + ternaryValue (fun j => b (j+n)) := by
  induction n with
  | zero => simp [prefixValue]
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,mul_add,ternaryValue_step]
    simp only [prefixValue,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,zero_add]
    simp only [Nat.add_succ, Nat.succ_add, add_assoc]

/-- The real amplitude with scaled Cantor digits, before making the
specific choice of halting digits. -/
def ternaryEncodedAmplitude (b : ℕ → Bool) : ℝ := 1/4 + (1/8)*ternaryValue b

theorem ternaryEncodedAmplitude_mem (b : ℕ → Bool) :
    ternaryEncodedAmplitude b ∈ Set.Icc (1/4 : ℝ) (5/16) := by
  have h₀ := ternaryValue_nonneg b
  have h₁ := ternaryValue_le_half b
  unfold ternaryEncodedAmplitude
  exact ⟨by linarith,by linarith⟩

/-- A rational name is encoded by a numerator and denominator minus one. -/
def rationalNameValue (a : ℕ × ℕ) : ℝ := (a.1 : ℝ)/((a.2 : ℝ)+1)

/-- A positive real has a computable rational name if a computable sequence
of numerator/denominator codes attains the prescribed binary accuracy. -/
def HasComputableRationalName (x : ℝ) : Prop :=
  ∃ f : ℕ → ℕ × ℕ, Computable f ∧ ∀ n, |rationalNameValue (f n)-x| ≤ (1/2 : ℝ)^n

/-- Extract a ternary `0` or `1` digit from one sufficiently precise
rational sample by integer division and reduction modulo three. -/
def ternaryDigitFromSample (n : ℕ) (a : ℕ × ℕ) : ℕ :=
  ((32*3^(n+1)*a.1+(a.2+1))/(4*(a.2+1))) % 3

theorem ternaryDigitFromSample_correct (b : ℕ → Bool) (n : ℕ) (a : ℕ × ℕ)
    (h : |rationalNameValue a - ternaryEncodedAmplitude b| ≤ (1/2 : ℝ)^(2*n+8)) :
    ternaryDigitFromSample n a = bit (b n) := by
  let M := 2*3^(n+1)+prefixValue b (n+1)
  let c := 8*(3 : ℝ)^(n+1)
  let z := c*rationalNameValue a+1/4
  have hc : 0 < c := by dsimp [c]; positivity
  have hform : c*ternaryEncodedAmplitude b = (M : ℝ) + ternaryValue (fun j => b (j+(n+1))) := by
    simp only [c,ternaryEncodedAmplitude,M,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    rw [mul_add]
    have he : 8*(3 : ℝ)^(n+1)*(1/8*ternaryValue b) = (3 : ℝ)^(n+1)*ternaryValue b := by ring
    rw [he,scaled_ternaryValue]
    ring
  have hprecision : c*(1/2 : ℝ)^(2*n+8) ≤ 3/32 := by
    have hpow : (3 : ℝ)^n ≤ (4 : ℝ)^n := by gcongr; norm_num
    have he : c*(1/2 : ℝ)^(2*n+8) = (3/32)*((3 : ℝ)^n/(4 : ℝ)^n) := by
      simp only [c,pow_add,pow_mul]
      norm_num
      rw [div_pow]
      ring
    rw [he]
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr hpow)
  have herror : |c*rationalNameValue a - c*ternaryEncodedAmplitude b| ≤ 3/32 := by
    rw [← mul_sub,abs_mul,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left h hc.le).trans hprecision
  have ht₀ := ternaryValue_nonneg (fun j => b (j+(n+1)))
  have ht₁ := ternaryValue_le_half (fun j => b (j+(n+1)))
  have hz : (M : ℝ) ≤ z ∧ z < (M : ℝ)+1 := by
    rw [abs_le,hform] at herror
    dsimp only [z]
    exact ⟨by linarith only [herror.1,ht₀],by linarith only [herror.2,ht₁]⟩
  have hfloor : ⌊z⌋₊ = M := (Nat.floor_eq_iff ((Nat.cast_nonneg M).trans hz.1)).mpr hz
  have hdiv : ((32*3^(n+1)*a.1+(a.2+1))/(4*(a.2+1)) : ℕ) = ⌊z⌋₊ := by
    have hz' : z = (((32*3^(n+1)*a.1+(a.2+1) : ℕ) : ℝ) /
        ((4*(a.2+1) : ℕ) : ℝ)) := by
      simp only [z,c,rationalNameValue,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
      field_simp
      ring
    rw [hz',Nat.floor_div_natCast,Nat.floor_natCast]
  rw [ternaryDigitFromSample,hdiv,hfloor]
  have hbit : bit (b n) < 3 := (bit_le_one (b n)).trans_lt (by decide)
  simp [M,prefixValue,Nat.pow_succ',Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hbit]

private theorem computable_precision : Computable fun n : ℕ => 2*n+8 :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 8)).to_comp

private theorem computable_ternaryDigitFromSample :
    Computable₂ ternaryDigitFromSample := by
  let X := ℕ × (ℕ × ℕ)
  have hn : Primrec fun x : X => x.1+1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have hp : Primrec fun x : X => (3 : ℕ)^(x.1+1) :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 3) hn
  have hd : Primrec fun x : X => x.2.2+1 :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
  have hm : Primrec fun x : X => 32*3^(x.1+1)*x.2.1 :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 32) hp) (Primrec.fst.comp Primrec.snd)
  have hnum := Primrec.nat_add.comp hm hd
  have hden := Primrec.nat_mul.comp (Primrec.const 4) hd
  exact (Primrec.nat_mod.comp (Primrec.nat_div.comp hnum hden) (Primrec.const 3)).to_comp.to₂

theorem computable_of_ternaryEncodedAmplitude_name (b : ℕ → Bool)
    (h : HasComputableRationalName (ternaryEncodedAmplitude b)) : Computable b := by
  obtain ⟨f,hf,herr⟩ := h
  have hread : Computable (fun n => ternaryDigitFromSample n (f (2*n+8))) :=
    computable_ternaryDigitFromSample.comp Computable.id (hf.comp computable_precision)
  apply (Primrec.beq.to_comp.comp hread (Computable.const 1)).of_eq
  intro n
  rw [ternaryDigitFromSample_correct b n _ (herr (2*n+8))]
  cases b n <;> decide

open Nat.Partrec.Code in
/-- Binary halting digits for the standard effective enumeration in Mathlib.
Input `0` is fixed throughout. -/
def haltingBits (n : ℕ) : Bool := by
  classical
  exact decide (eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom

/-- Class 120's explicit amplitude in terms of the halting digits. -/
def etaHalting : ℝ := ternaryEncodedAmplitude haltingBits

theorem etaHalting_mem : etaHalting ∈ Set.Icc (1/4 : ℝ) (5/16) := ternaryEncodedAmplitude_mem _

/-- The encoding with `0,1` digits and factor `1/8` equals the stated
Class 120 encoding with `0,2` digits and factor `1/16`. -/
theorem etaHalting_eq_tsum : etaHalting = 1/4 + (1/16)*
    (∑' n : ℕ, 2*(if haltingBits n then (1 : ℝ) else 0)*(1/3)^(n+1)) := by
  have h (n : ℕ) : 2*(if haltingBits n then (1 : ℝ) else 0)*(1/3)^(n+1) =
      2*Real.ofDigitsTerm (bitDigits haltingBits) n := by
    unfold Real.ofDigitsTerm bitDigits bit
    simp only [one_div,inv_pow,Nat.cast_ofNat]
    cases haltingBits n <;> norm_num
  simp only [etaHalting,ternaryEncodedAmplitude,ternaryValue,Real.ofDigits,h,tsum_mul_left]
  ring

theorem etaHalting_noComputableRationalName : ¬ HasComputableRationalName etaHalting := by
  intro h
  have hb := computable_of_ternaryEncodedAmplitude_name haltingBits h
  apply ComputablePred.halting_problem 0
  rw [ComputablePred.computable_iff]
  refine ⟨haltingBits ∘ encode,hb.comp Primrec.encode.to_comp,?_⟩
  funext c
  simp [haltingBits, Denumerable.ofNat_encode]

end PeriodicAcoustic.Inertia.R159
