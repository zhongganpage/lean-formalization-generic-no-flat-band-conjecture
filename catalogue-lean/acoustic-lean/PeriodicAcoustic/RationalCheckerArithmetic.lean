import Mathlib.Computability.Primrec.List
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.GCD.Basic

/-! Primitive recursive arithmetic for the canonical rational codes
consumed by the exact finite certificate checker. -/

namespace PeriodicAcoustic

open Encodable

theorem primrec_nat_gcd : Primrec₂ Nat.gcd := by
  let p (mn : ℕ × ℕ) (d : ℕ) := d ∣ mn.1 ∧ d ∣ mn.2
  have hp₁ : PrimrecRel fun (mn : ℕ × ℕ) (d : ℕ) => d ∣ mn.1 :=
    (Primrec.eq.comp₂ (Primrec.nat_mod.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (Primrec.const 0).to₂).of_eq fun _ _ => Nat.dvd_iff_mod_eq_zero.symm
  have hp₂ : PrimrecRel fun (mn : ℕ × ℕ) (d : ℕ) => d ∣ mn.2 :=
    (Primrec.eq.comp₂ (Primrec.nat_mod.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
      (Primrec.const 0).to₂).of_eq fun _ _ => Nat.dvd_iff_mod_eq_zero.symm
  have hp : PrimrecRel p := PrimrecPred.and hp₁ hp₂
  apply (Primrec.nat_findGreatest (Primrec.nat_max.comp Primrec.fst Primrec.snd) hp).to₂.of_eq
  intro m n
  change (max m n).findGreatest (p (m,n)) = m.gcd n
  have hbound : m.gcd n ≤ max m n := by
    by_cases hm : m = 0
    · simp [hm]
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.gcd_dvd_left m n)).trans (le_max_left _ _)
  have hg : p (m,n) (m.gcd n) := ⟨Nat.gcd_dvd_left m n,Nat.gcd_dvd_right m n⟩
  refine le_antisymm ?_ (Nat.le_findGreatest hbound hg)
  have hd := Nat.findGreatest_spec hbound hg
  by_cases hgcd : m.gcd n = 0
  · obtain ⟨rfl,rfl⟩ := Nat.gcd_eq_zero_iff.mp hgcd
    rfl
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hgcd) (Nat.dvd_gcd hd.1 hd.2)

/-- The magnitude of an integer encoded as a natural number using the
standard alternating nonnegative and negative codes. -/
def signedCodeMagnitude (c : ℕ) : ℕ := c.div2 + (bif c.bodd then 1 else 0)

theorem signedCodeMagnitude_encode (z : ℤ) : signedCodeMagnitude (encode z) = z.natAbs := by
  cases z with
  | ofNat n =>
    change (2*n).div2 + (bif (2*n).bodd then 1 else 0) = n
    rw [Nat.div2_val]
    simp
  | negSucc n =>
    change (2*n+1).div2 + (bif (2*n+1).bodd then 1 else 0) = n+1
    rw [Nat.div2_val]
    simp
    omega

theorem primrec_signedCodeMagnitude : Primrec signedCodeMagnitude :=
  Primrec.nat_add.comp Primrec.nat_div2 (Primrec.cond Primrec.nat_bodd (Primrec.const 1) (Primrec.const 0))

/-- Exact validity condition for the rational decoder's input code. -/
def canonicalRationalCode (c : ℕ) : Prop :=
  0 < c.unpair.2 ∧ (signedCodeMagnitude c.unpair.1).Coprime c.unpair.2

theorem primrec_canonicalRationalCode : PrimrecPred canonicalRationalCode := by
  let d (c : ℕ) := c.unpair.2
  have hd : Primrec d := Primrec.snd.comp Primrec.unpair
  have ha : Primrec fun c : ℕ => signedCodeMagnitude c.unpair.1 :=
    primrec_signedCodeMagnitude.comp (Primrec.fst.comp Primrec.unpair)
  exact (Primrec.nat_lt.comp (Primrec.const 0) hd).and
    (Primrec.eq.comp (primrec_nat_gcd.comp ha hd) (Primrec.const 1))

theorem canonicalRationalCode_iff_decode (c : ℕ) :
    canonicalRationalCode c ↔ (decode (α := ℚ) c).isSome = true := by
  have hr : (decode (α := ℚ) c).isSome =
      (decode (α := Σ z : ℤ, {d : ℕ // 0 < d ∧ z.natAbs.Coprime d}) c).isSome := by
    simp only [decode_ofEquiv,Option.isSome_map]
  rw [hr,decode_sigma_val,Denumerable.decode_eq_ofNat ℤ,Option.bind_some,Option.isSome_map]
  change canonicalRationalCode c ↔ (decodeSubtype (P := fun d => 0 < d ∧
    (Denumerable.ofNat ℤ c.unpair.1).natAbs.Coprime d) c.unpair.2).isSome = true
  simp only [decodeSubtype,decode_nat,Option.bind_some,canonicalRationalCode]
  rw [← signedCodeMagnitude_encode,Denumerable.encode_ofNat]
  split
  · rename_i h
    simp [h.1]
    exact h.2
  · rename_i h
    simp [h]

/-- The actual rational decoder accepts a primitive recursive set of codes. -/
theorem primrec_rationalDecode_isSome : Primrec (fun c : ℕ => (decode (α := ℚ) c).isSome) := by
  classical
  apply primrec_canonicalRationalCode.decide.of_eq
  intro c
  cases h : (decode (α := ℚ) c).isSome with
  | false => simp [canonicalRationalCode_iff_decode,h]
  | true => simp [canonicalRationalCode_iff_decode,h]

/-- Reduce the magnitude of a numerator and a denominator by their gcd.
As for `mkRat`, a zero denominator gives the rational zero. -/
def normalizedRationalMagnitude (m d : ℕ) : ℕ × ℕ :=
  if d = 0 then (0,1) else (m/(m.gcd d),d/(m.gcd d))

theorem primrec_normalizedRationalMagnitude : Primrec₂ normalizedRationalMagnitude := by
  let compGcd : ℕ × ℕ → ℕ := fun p => p.1.gcd p.2
  have hg : Primrec compGcd := primrec_nat_gcd.comp Primrec.fst Primrec.snd
  exact (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const (0,1))
    ((Primrec.nat_div.comp Primrec.fst hg).pair (Primrec.nat_div.comp Primrec.snd hg))).to₂

/-- The primitive recursive normalization agrees exactly with the magnitude
of the actual reduced numerator and the actual reduced denominator. -/
theorem normalizedRationalMagnitude_mkRat (z : ℤ) (d : ℕ) :
    normalizedRationalMagnitude z.natAbs d = ((mkRat z d).num.natAbs,(mkRat z d).den) := by
  by_cases hd : d = 0
  · simp [hd,normalizedRationalMagnitude,Rat.mkRat_def]
  · rw [normalizedRationalMagnitude,ite_eq_right hd,Rat.mkRat_def,dite_eq_right hd,Rat.normalize_eq hd]
    have hdiv : (↑(z.natAbs.gcd d) : ℤ) ∣ z := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    simp [Int.natAbs_ediv,hdiv]

private theorem integerCode_negative (z : ℤ) : (encode z).bodd = decide (z < 0) := by
  cases z with
  | ofNat n => change (2*n).bodd = _; simp
  | negSucc n => change (2*n+1).bodd = _; simp

private theorem integerCode_fromMagnitude (z : ℤ) :
    encode z = (bif (encode z).bodd then 2*(z.natAbs-1)+1 else 2*z.natAbs) := by
  cases z with
  | ofNat n => change 2*n = (bif (2*n).bodd then _ else _); simp
  | negSucc n => change 2*n+1 = (bif (2*n+1).bodd then _ else _); simp

/-- Normalize a coded signed numerator and natural denominator to the
standard canonical rational code. -/
def mkRatCode (z d : ℕ) : ℕ :=
  if d = 0 then Nat.pair 0 1 else
    let p := normalizedRationalMagnitude (signedCodeMagnitude z) d
    Nat.pair (bif z.bodd then 2*(p.1-1)+1 else 2*p.1) p.2

theorem primrec_mkRatCode : Primrec₂ mkRatCode := by
  let p (x : ℕ × ℕ) := normalizedRationalMagnitude (signedCodeMagnitude x.1) x.2
  have hp : Primrec p := primrec_normalizedRationalMagnitude.comp
    (primrec_signedCodeMagnitude.comp Primrec.fst) Primrec.snd
  have hm := Primrec.fst.comp hp
  have hm₂ := Primrec.nat_mul.comp (Primrec.const 2) hm
  have hneg₂ := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hm (Primrec.const 1))
  have hsign := Primrec.cond (Primrec.nat_bodd.comp Primrec.fst)
    (Primrec.nat_add.comp hneg₂ (Primrec.const 1)) hm₂
  exact (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const (Nat.pair 0 1))
    (Primrec₂.natPair.comp hsign (Primrec.snd.comp hp))).to₂

theorem mkRatCode_encode (z : ℤ) (d : ℕ) : mkRatCode (encode z) d = encode (mkRat z d) := by
  by_cases hd : d = 0
  · subst d
    rw [mkRatCode,ite_eq_left rfl,Rat.mkRat_def,dite_eq_left rfl]
    rfl
  · rw [mkRatCode,ite_eq_right hd,signedCodeMagnitude_encode,normalizedRationalMagnitude_mkRat]
    change Nat.pair _ (mkRat z d).den = Nat.pair (encode (mkRat z d).num) (mkRat z d).den
    have hsign : (encode (mkRat z d).num).bodd = (encode z).bodd := by
      simp only [integerCode_negative,Rat.mkRat_def,dite_eq_right hd,Rat.normalize_eq hd]
      have hp : (0 : ℤ) < (↑(z.natAbs.gcd d) : ℤ) :=
        Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hd))
      by_cases hz : z < 0
      · simp [hz,Int.ediv_neg_of_neg_of_pos hz hp]
      · simp [hz,not_lt.mpr (Int.ediv_nonneg (not_lt.mp hz) hp.le)]
    rw [← hsign,← integerCode_fromMagnitude]

end PeriodicAcoustic
