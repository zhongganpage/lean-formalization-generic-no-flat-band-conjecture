import PeriodicAcoustic.RationalCheckerArithmetic
import Mathlib.Tactic.Ring

/-! The exact arithmetic and order on the standard encoded rational
numbers, represented by primitive recursive natural-number functions. -/

namespace PeriodicAcoustic

open Encodable

private def signedPositive (c : ℕ) : ℕ := bif c.bodd then 0 else c.div2

private def signedNegative (c : ℕ) : ℕ := bif c.bodd then c.div2+1 else 0

private theorem primrec_signedPositive : Primrec signedPositive :=
  Primrec.cond Primrec.nat_bodd (Primrec.const 0) Primrec.nat_div2

private theorem primrec_signedNegative : Primrec signedNegative :=
  Primrec.cond Primrec.nat_bodd (Primrec.nat_add.comp Primrec.nat_div2 (Primrec.const 1)) (Primrec.const 0)

private theorem signedParts_encode (z : ℤ) :
    (signedPositive (encode z) : ℤ) - signedNegative (encode z) = z := by
  cases z with
  | ofNat n =>
    change ((signedPositive (2*n) : ℕ) : ℤ) - signedNegative (2*n) = n
    simp [signedPositive,signedNegative]
  | negSucc n =>
    change ((signedPositive (2*n+1) : ℕ) : ℤ) - signedNegative (2*n+1) = Int.negSucc n
    simp only [signedPositive,signedNegative,Nat.bodd_add,Nat.bodd_mul]
    simp [Nat.div2_val]
    omega

private def signedDifference (p n : ℕ) : ℕ :=
  if n ≤ p then 2*(p-n) else 2*(n-p-1)+1

private theorem primrec_signedDifference : Primrec₂ signedDifference := by
  have hp : Primrec (fun x : ℕ × ℕ => 2*(x.1-x.2)) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
  have hn : Primrec (fun x : ℕ × ℕ => 2*(x.2-x.1-1)+1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))
      (Primrec.const 1)
  exact (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst) hp hn).to₂

private theorem signedDifference_encode (p n : ℕ) :
    signedDifference p n = encode ((p : ℤ) - n) := by
  by_cases h : n ≤ p
  · rw [signedDifference,ite_eq_left h,← Int.ofNat_sub h]
    rfl
  · have he : (p : ℤ)-n = Int.negSucc (n-p-1) := by omega
    rw [signedDifference,ite_eq_right h,he]
    rfl

/-- Addition of two integers in the standard alternating encoding. -/
def intAddCode (a b : ℕ) : ℕ :=
  signedDifference (signedPositive a + signedPositive b) (signedNegative a + signedNegative b)

/-- Negation of an integer in the standard alternating encoding. -/
def intNegCode (a : ℕ) : ℕ := signedDifference (signedNegative a) (signedPositive a)

/-- Multiplication of two integers in the standard alternating encoding. -/
def intMulCode (a b : ℕ) : ℕ :=
  signedDifference (signedPositive a*signedPositive b + signedNegative a*signedNegative b)
    (signedPositive a*signedNegative b + signedNegative a*signedPositive b)

/-- Comparison of two integers in the standard alternating encoding. -/
def intLeCode (a b : ℕ) : Bool :=
  decide (signedPositive a + signedNegative b ≤ signedPositive b + signedNegative a)

theorem primrec_intAddCode : Primrec₂ intAddCode :=
  (primrec_signedDifference.comp
    (Primrec.nat_add.comp (primrec_signedPositive.comp Primrec.fst) (primrec_signedPositive.comp Primrec.snd))
    (Primrec.nat_add.comp (primrec_signedNegative.comp Primrec.fst) (primrec_signedNegative.comp Primrec.snd))).to₂

theorem primrec_intNegCode : Primrec intNegCode :=
  primrec_signedDifference.comp primrec_signedNegative primrec_signedPositive

theorem primrec_intMulCode : Primrec₂ intMulCode := by
  let X := ℕ × ℕ
  have p₁ : Primrec fun x : X => signedPositive x.1 := primrec_signedPositive.comp Primrec.fst
  have p₂ : Primrec fun x : X => signedPositive x.2 := primrec_signedPositive.comp Primrec.snd
  have n₁ : Primrec fun x : X => signedNegative x.1 := primrec_signedNegative.comp Primrec.fst
  have n₂ : Primrec fun x : X => signedNegative x.2 := primrec_signedNegative.comp Primrec.snd
  exact (primrec_signedDifference.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp p₁ p₂) (Primrec.nat_mul.comp n₁ n₂))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp p₁ n₂) (Primrec.nat_mul.comp n₁ p₂))).to₂

theorem primrec_intLeCode : Primrec₂ intLeCode :=
  ((Primrec.nat_le.comp
    (Primrec.nat_add.comp (primrec_signedPositive.comp Primrec.fst) (primrec_signedNegative.comp Primrec.snd))
    (Primrec.nat_add.comp (primrec_signedPositive.comp Primrec.snd) (primrec_signedNegative.comp Primrec.fst))).decide).to₂

theorem intAddCode_encode (a b : ℤ) : intAddCode (encode a) (encode b) = encode (a+b) := by
  rw [intAddCode,signedDifference_encode]
  congr 1
  push_cast
  conv_rhs => rw [← signedParts_encode a,← signedParts_encode b]
  ring

theorem intNegCode_encode (a : ℤ) : intNegCode (encode a) = encode (-a) := by
  rw [intNegCode,signedDifference_encode]
  congr 1
  conv_rhs => rw [← signedParts_encode a]
  ring

theorem intMulCode_encode (a b : ℤ) : intMulCode (encode a) (encode b) = encode (a*b) := by
  rw [intMulCode,signedDifference_encode]
  congr 1
  push_cast
  conv_rhs => rw [← signedParts_encode a,← signedParts_encode b]
  ring

theorem intLeCode_encode (a b : ℤ) : intLeCode (encode a) (encode b) = decide (a ≤ b) := by
  unfold intLeCode
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have ha := signedParts_encode a
  have hb := signedParts_encode b
  omega

private def natToIntCode (a : ℕ) : ℕ := 2*a

private theorem primrec_natToIntCode : Primrec natToIntCode :=
  Primrec.nat_mul.comp (Primrec.const 2) Primrec.id

private theorem natToIntCode_encode (a : ℕ) : natToIntCode a = encode (a : ℤ) := rfl

private theorem unpair_ratCode (q : ℚ) : (encode q).unpair = (encode q.num,q.den) := by
  change (Nat.pair (encode q.num) q.den).unpair = _
  exact Nat.unpair_pair _ _

private def numeratorTimesDenominator (a b : ℕ) : ℕ :=
  intMulCode a.unpair.1 (natToIntCode b.unpair.2)

private theorem primrec_numeratorTimesDenominator : Primrec₂ numeratorTimesDenominator :=
  (primrec_intMulCode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    (primrec_natToIntCode.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).to₂

private theorem numeratorTimesDenominator_encode (a b : ℚ) :
    numeratorTimesDenominator (encode a) (encode b) = encode (a.num*(b.den : ℤ)) := by
  rw [numeratorTimesDenominator,unpair_ratCode a,unpair_ratCode b,natToIntCode_encode,intMulCode_encode]

/-- Add coded rationals by cross multiplication and exact normalization. -/
def ratAddCode (a b : ℕ) : ℕ :=
  mkRatCode (intAddCode (numeratorTimesDenominator a b) (numeratorTimesDenominator b a)) (a.unpair.2*b.unpair.2)

/-- Negate a coded rational. -/
def ratNegCode (a : ℕ) : ℕ := mkRatCode (intNegCode a.unpair.1) a.unpair.2

/-- Multiply coded rationals and reduce the result. -/
def ratMulCode (a b : ℕ) : ℕ :=
  mkRatCode (intMulCode a.unpair.1 b.unpair.1) (a.unpair.2*b.unpair.2)

/-- Compare coded rationals by signed cross multiplication. -/
def ratLeCode (a b : ℕ) : Bool := intLeCode (numeratorTimesDenominator a b) (numeratorTimesDenominator b a)

theorem primrec_ratAddCode : Primrec₂ ratAddCode :=
  (primrec_mkRatCode.comp
    (primrec_intAddCode.comp primrec_numeratorTimesDenominator primrec_numeratorTimesDenominator.swap)
    (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).to₂

theorem primrec_ratNegCode : Primrec ratNegCode :=
  primrec_mkRatCode.comp (primrec_intNegCode.comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.snd.comp Primrec.unpair)

theorem primrec_ratMulCode : Primrec₂ ratMulCode :=
  (primrec_mkRatCode.comp
    (primrec_intMulCode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
    (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).to₂

theorem primrec_ratLeCode : Primrec₂ ratLeCode :=
  (primrec_intLeCode.comp primrec_numeratorTimesDenominator primrec_numeratorTimesDenominator.swap).to₂

theorem ratAddCode_encode (a b : ℚ) : ratAddCode (encode a) (encode b) = encode (a+b) := by
  rw [ratAddCode,numeratorTimesDenominator_encode,numeratorTimesDenominator_encode,
    unpair_ratCode a,unpair_ratCode b,intAddCode_encode,mkRatCode_encode,Rat.add_def']

theorem ratNegCode_encode (a : ℚ) : ratNegCode (encode a) = encode (-a) := by
  rw [ratNegCode,unpair_ratCode,intNegCode_encode,mkRatCode_encode,Rat.mkRat_eq_divInt,Rat.neg_def]

theorem ratMulCode_encode (a b : ℚ) : ratMulCode (encode a) (encode b) = encode (a*b) := by
  rw [ratMulCode,unpair_ratCode a,unpair_ratCode b,intMulCode_encode,mkRatCode_encode,Rat.mul_eq_mkRat]

theorem ratLeCode_encode (a b : ℚ) : ratLeCode (encode a) (encode b) = decide (a ≤ b) := by
  rw [ratLeCode,numeratorTimesDenominator_encode,numeratorTimesDenominator_encode,intLeCode_encode]
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact (Rat.le_iff a b).symm)

/-- Subtraction of two coded rationals. -/
def ratSubCode (a b : ℕ) : ℕ := ratAddCode a (ratNegCode b)

/-- Strict comparison of two coded rationals. -/
def ratLtCode (a b : ℕ) : Bool := !(ratLeCode b a)

/-- Invert a coded rational, including Lean's inversion of zero. -/
def ratInvCode (a : ℕ) : ℕ :=
  let n := a.unpair.1
  let d := natToIntCode a.unpair.2
  mkRatCode (bif intLeCode 0 n then d else intNegCode d) (signedCodeMagnitude n)

/-- Division of two coded rationals. -/
def ratDivCode (a b : ℕ) : ℕ := ratMulCode a (ratInvCode b)

theorem primrec_ratSubCode : Primrec₂ ratSubCode :=
  (primrec_ratAddCode.comp Primrec.fst (primrec_ratNegCode.comp Primrec.snd)).to₂

theorem primrec_ratLtCode : Primrec₂ ratLtCode :=
  (Primrec.not.comp (primrec_ratLeCode.swap.comp Primrec.fst Primrec.snd)).to₂

theorem primrec_ratInvCode : Primrec ratInvCode := by
  have hn := Primrec.fst.comp Primrec.unpair
  have hd := primrec_natToIntCode.comp (Primrec.snd.comp Primrec.unpair)
  exact primrec_mkRatCode.comp
    (Primrec.cond (primrec_intLeCode.comp (Primrec.const 0) hn) hd (primrec_intNegCode.comp hd))
    (primrec_signedCodeMagnitude.comp hn)

theorem primrec_ratDivCode : Primrec₂ ratDivCode :=
  (primrec_ratMulCode.comp Primrec.fst (primrec_ratInvCode.comp Primrec.snd)).to₂

theorem ratSubCode_encode (a b : ℚ) : ratSubCode (encode a) (encode b) = encode (a-b) := by
  rw [ratSubCode,ratNegCode_encode,ratAddCode_encode,sub_eq_add_neg]

theorem ratLtCode_encode (a b : ℚ) : ratLtCode (encode a) (encode b) = decide (a < b) := by
  rw [ratLtCode,ratLeCode_encode]
  by_cases h : b ≤ a
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem ratInvCode_encode (a : ℚ) : ratInvCode (encode a) = encode a⁻¹ := by
  rw [ratInvCode,unpair_ratCode,natToIntCode_encode]
  change mkRatCode (bif intLeCode (encode (0 : ℤ)) (encode a.num) then encode (a.den : ℤ)
    else intNegCode (encode (a.den : ℤ))) (signedCodeMagnitude (encode a.num)) = _
  rw [intLeCode_encode,intNegCode_encode,signedCodeMagnitude_encode]
  rw [Bool.cond_decide,← apply_ite (f := encode),mkRatCode_encode]
  congr 1
  rw [Rat.inv_def,Rat.mkRat_eq_divInt]
  generalize a.num = n
  cases n with
  | ofNat k => simp
  | negSucc k =>
    have h : Int.negSucc k = -((k+1 : ℕ) : ℤ) := by omega
    rw [ite_eq_right (show ¬ 0 ≤ Int.negSucc k by omega)]
    change Rat.divInt (-↑a.den) (↑(k+1 : ℕ)) = Rat.divInt (↑a.den) (Int.negSucc k)
    rw [h,Rat.divInt_neg]

theorem ratDivCode_encode (a b : ℚ) : ratDivCode (encode a) (encode b) = encode (a/b) := by
  rw [ratDivCode,ratInvCode_encode,ratMulCode_encode,Rat.div_def]

/-- A checked operation returns `none` on an invalid rational code. -/
def checkedRationalCode (f : ℕ → α) (c : ℕ) : Option α :=
  bif (decode (α := ℚ) c).isSome then some (f c) else none

/-- A checked operation on two inputs returns `none` when either code is invalid. -/
def checkedRationalCodes (f : ℕ → ℕ → α) (a b : ℕ) : Option α :=
  bif (decode (α := ℚ) a).isSome && (decode (α := ℚ) b).isSome then some (f a b) else none

theorem primrec_checkedRationalCode {α : Type*} [Primcodable α] {f : ℕ → α} (hf : Primrec f) :
    Primrec (checkedRationalCode f) :=
  Primrec.cond primrec_rationalDecode_isSome (Primrec.option_some_iff.mpr hf) (Primrec.const none)

theorem primrec_checkedRationalCodes {α : Type*} [Primcodable α] {f : ℕ → ℕ → α} (hf : Primrec₂ f) :
    Primrec₂ (checkedRationalCodes f) :=
  (Primrec.cond (Primrec.and.comp (primrec_rationalDecode_isSome.comp Primrec.fst)
    (primrec_rationalDecode_isSome.comp Primrec.snd))
    (Primrec.option_some_iff.mpr hf) (Primrec.const none)).to₂

theorem checkedRationalCode_encode (f : ℕ → α) (a : ℚ) :
    checkedRationalCode f (encode a) = some (f (encode a)) := by
  simp [checkedRationalCode,Encodable.encodek]

theorem checkedRationalCodes_encode (f : ℕ → ℕ → α) (a b : ℚ) :
    checkedRationalCodes f (encode a) (encode b) = some (f (encode a) (encode b)) := by
  simp [checkedRationalCodes,Encodable.encodek]

theorem checkedRationalCodes_eq_none_iff (f : ℕ → ℕ → α) (a b : ℕ) :
    checkedRationalCodes f a b = none ↔ decode (α := ℚ) a = none ∨ decode (α := ℚ) b = none := by
  cases ha : decode (α := ℚ) a <;> cases hb : decode (α := ℚ) b <;>
    simp [checkedRationalCodes,ha,hb]

/-- Every successfully decoded rational code is the standard code of its
value. Thus the raw-code operations apply to every accepted input. -/
theorem encode_rat_of_decode {c : ℕ} {q : ℚ} (h : decode (α := ℚ) c = some q) : encode q = c := by
  have hc := (canonicalRationalCode_iff_decode c).mpr (by simp [h])
  let z := Denumerable.ofNat ℤ c.unpair.1
  let d := c.unpair.2
  have hd : 0 < d := hc.1
  have hp : z.natAbs.Coprime d := by
    rw [← signedCodeMagnitude_encode,show encode z = c.unpair.1 from Denumerable.encode_ofNat _]
    exact hc.2
  let r : ℚ := ⟨z,d,hd.ne',hp⟩
  have hr : encode r = c := by
    change Nat.pair (encode (Denumerable.ofNat ℤ c.unpair.1)) c.unpair.2 = c
    rw [Denumerable.encode_ofNat,Nat.pair_unpair]
  have hdec : decode c = some r := by rw [← hr,Encodable.encodek]
  rwa [Option.some.inj (hdec.symm.trans h)] at hr

theorem checkedRationalCodes_of_decode (f : ℕ → ℕ → α) {a b : ℕ} {q r : ℚ}
    (ha : decode (α := ℚ) a = some q) (hb : decode (α := ℚ) b = some r) :
    checkedRationalCodes f a b = some (f (encode q) (encode r)) := by
  rw [← encode_rat_of_decode ha,← encode_rat_of_decode hb]
  exact checkedRationalCodes_encode f q r

end PeriodicAcoustic
