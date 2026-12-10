import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Encodable.Pi
import PeriodicAcoustic.FirstPassingCode
import PeriodicAcoustic.RationalSchurIntervalCheck

/-! Executable enumeration of the finite data for exact rational Schur
interval certificates. The proof of an interval's validity is recovered
from the Boolean checker. -/

open Set Matrix

namespace PeriodicAcoustic.RationalTrigTensor

private instance : Encodable GaussianRat :=
  Encodable.ofLeftInverse (fun q => (q.re, q.im)) (fun p : ℚ × ℚ => ⟨p.1, p.2⟩)
    (fun ⟨_, _⟩ => rfl)

private instance {ι κ α : Type} [Fintype ι] [Fintype κ] [Encodable ι] [Encodable κ]
    [Encodable α] : Encodable (Matrix ι κ α) :=
  Encodable.ofLeftInverse (fun M : Matrix ι κ α => fun i j => M i j) Matrix.of (fun _ => rfl)

private instance {ι : Type} [Fintype ι] [Encodable ι] : Encodable (Inertia.RationalFactor ι) :=
  Encodable.ofLeftInverse
    (fun c => (c.transform, c.leftInverse, c.pivots))
    (fun p : Matrix ι ι ℚ × Matrix ι ι ℚ × (ι → ℚ) => ⟨p.1, p.2.1, p.2.2⟩)
    (fun ⟨_, _, _⟩ => rfl)

/-- The encoding shared by finite enumeration of the exact Schur witnesses. -/
@[instance_reducible]
def gaussianGramWitnessEncodable {ι : Type} [Fintype ι] [Encodable ι] : Encodable (GaussianGramWitness ι) :=
  Encodable.ofLeftInverse (fun c => (c.bound, c.factor))
    (fun p : ℚ × Inertia.RationalFactor (ι ⊕ ι) => ⟨p.1, p.2⟩) (fun ⟨_, _⟩ => rfl)

private instance {ι : Type} [Fintype ι] [Encodable ι] : Encodable (GaussianGramWitness ι) :=
  gaussianGramWitnessEncodable

/-- Encode the two finite Fourier trial matrices. -/
@[instance_reducible]
def schurTrialEncodable (S F : Finset Index) : Encodable (SchurTrial S F) :=
  Encodable.ofLeftInverse (fun c => (c.right, c.left))
    (fun p : Matrix F S GaussianRat × Matrix S F GaussianRat => ⟨p.1, p.2⟩)
    (fun ⟨_, _⟩ => rfl)

private instance (S F : Finset Index) : Encodable (SchurTrial S F) := schurTrialEncodable S F

private instance (S : Finset Index) : Encodable (SchurIntervalWitness S) :=
  letI : Encodable Index := inferInstanceAs (Encodable (Fin 3 → ℤ))
  let G := GaussianGramWitness S
  Encodable.ofLeftInverse
    (fun c => (c.cubeRadius, c.phaseBound, c.leftLo, c.leftHi,
      c.rightLo, c.rightHi, c.midpoint, c.slope))
    (fun p : ℕ × ℚ × G × G × G × G × G × G =>
      let ⟨radius, bound, leftLo, leftHi, rightLo, rightHi, midpoint, slope⟩ := p
      ⟨radius, bound, leftLo, leftHi, rightLo, rightHi, midpoint, slope⟩)
    (fun ⟨_, _, _, _, _, _, _, _⟩ => rfl)

/-- The exact finite fields of a certificate, prior to checking them. -/
structure RawSchurInterval where
  phase : Fin 3 → GaussianRat
  lo : ℚ
  hi : ℚ
  retained : Finset Index
  exterior : Finset Index
  trial : SchurTrial retained exterior
  witness : SchurIntervalWitness retained

namespace RawSchurInterval

instance : Encodable RawSchurInterval :=
  Encodable.ofLeftInverse
    (fun c => (c.phase, c.lo, c.hi, ⟨c.retained, c.exterior, c.trial, c.witness⟩))
    (fun p : (Fin 3 → GaussianRat) × ℚ × ℚ ×
        (Σ S F : Finset Index, SchurTrial S F × SchurIntervalWitness S) =>
      ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩)
    (fun ⟨_, _, _, _, _, _, _⟩ => rfl)

/-- Decode all candidate data with code strictly below `fuel`. -/
def candidates (fuel : ℕ) : List RawSchurInterval :=
  (List.range fuel).filterMap (Encodable.decode (α := RawSchurInterval))

theorem mem_candidates_of_encode_lt {c : RawSchurInterval} {fuel : ℕ}
    (h : Encodable.encode c < fuel) : c ∈ candidates fuel :=
  List.mem_filterMap.mpr ⟨Encodable.encode c, List.mem_range.mpr h, Encodable.encodek c⟩

/-- Apply the exact interval checker to previously unchecked finite data. -/
def check (c : RawSchurInterval) (A : RationalTrigTensor) (a upper : ℚ) : Bool :=
  A.schurIntervalCheck c.phase a upper c.lo c.hi c.trial c.witness

/-- Erase the proofs to retain only encodable finite data. -/
def ofCertified {A : RationalTrigTensor} {a upper : ℚ}
    (c : CertifiedSchurInterval A a upper) : RawSchurInterval :=
  ⟨c.phase, c.lo, c.hi, c.retained, c.exterior, c.trial, c.witness⟩

theorem check_ofCertified {A : RationalTrigTensor} {a upper : ℚ}
    (c : CertifiedSchurInterval A a upper) : (ofCertified c).check A a upper = true :=
  c.check_eq_true

/-- Recover the certificate proofs from the exact check. -/
def certify (c : RawSchurInterval) {A : RationalTrigTensor} {a upper : ℚ}
    (h : c.check A a upper = true) : CertifiedSchurInterval A a upper :=
  let hPass := (A.schurIntervalCheck_iff c.phase a upper c.lo c.hi c.trial c.witness).mp h
  ⟨c.phase, c.lo, c.hi, c.retained, c.exterior, c.trial, c.witness, hPass.1, hPass.2⟩

/-- Search all codes below `fuel` for a valid certificate whose open
interval contains the rational normalized energy `e`. -/
def searchAt (A : RationalTrigTensor) (a upper e : ℚ) (fuel : ℕ) : Option RawSchurInterval :=
  (candidates fuel).find? fun c => decide (c.lo < e ∧ e < c.hi) && c.check A a upper

theorem searchAt_sound {A : RationalTrigTensor} {a upper e : ℚ} {fuel : ℕ}
    {c : RawSchurInterval} (h : searchAt A a upper e fuel = some c) :
    (c.lo < e ∧ e < c.hi) ∧ c.check A a upper = true := by
  have hCheck := List.find?_some h
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hCheck

theorem searchAt_eventually_succeeds_of_certificate {A : RationalTrigTensor} {a upper e : ℚ}
    {c : RawSchurInterval} (hlo : c.lo < e) (hhi : e < c.hi) (hc : c.check A a upper = true) :
    ∀ fuel > Encodable.encode c, ∃ found, searchAt A a upper e fuel = some found := by
  intro fuel hfuel
  cases hs : searchAt A a upper e fuel with
  | some found => exact ⟨found, rfl⟩
  | none =>
    have hc' := List.find?_eq_none.mp hs c (mem_candidates_of_encode_lt hfuel)
    simp [hlo, hhi, hc] at hc'

/-- The bounded search succeeds for some fuel exactly when the normalized
rational energy lies outside the flat-band set of the physical tensor. -/
theorem not_flat_iff_searchAt_succeeds (A : RationalTrigTensor) (a upper e : ℚ) (ha : 0 < a)
    (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤
      (upper : ℝ) * (∑ i, v i ^ 2)) :
    ¬ Flat A.toTrig.field (fourierEnergyUnit * (e : ℝ)) ↔
      ∃ fuel found, searchAt A a upper e fuel = some found := by
  constructor
  · intro h
    obtain ⟨c, _, hc⟩ := (A.not_flat_iff_exists_certifiedSchurInterval a upper ha hell hupper _).mp h
    have hLo := lt_of_mul_lt_mul_left hc.1 fourierEnergyUnit_pos.le
    have hHi := lt_of_mul_lt_mul_left hc.2 fourierEnergyUnit_pos.le
    have hlo : (ofCertified c).lo < e := by exact_mod_cast hLo
    have hhi : e < (ofCertified c).hi := by exact_mod_cast hHi
    let fuel := Encodable.encode (ofCertified c) + 1
    obtain ⟨found, hfound⟩ := searchAt_eventually_succeeds_of_certificate hlo hhi (check_ofCertified c)
      fuel (Nat.lt_succ_self _)
    exact ⟨fuel, found, hfound⟩
  · rintro ⟨fuel, c, hc⟩
    obtain ⟨⟨hlo, hhi⟩, hCheck⟩ := searchAt_sound hc
    have hlo' : (c.lo : ℝ) < (e : ℝ) := by exact_mod_cast hlo
    have hhi' : (e : ℝ) < (c.hi : ℝ) := by exact_mod_cast hhi
    have hE : fourierEnergyUnit * (e : ℝ) ∈ (c.certify hCheck).energyInterval :=
      ⟨mul_le_mul_of_nonneg_left hlo'.le fourierEnergyUnit_pos.le,
        mul_le_mul_of_nonneg_left hhi'.le fourierEnergyUnit_pos.le⟩
    exact (noFlatOn_iff_not_flat _ _).mp ((c.certify hCheck).noFlatOn_energyInterval hell hupper) _ hE

/-- Decode and test one code. This permits an increasing-code search without
recomputing the earlier checks. -/
def checkCodeAt (A : RationalTrigTensor) (a upper e : ℚ) (n : ℕ) : Option RawSchurInterval :=
  (Encodable.decode n).filter fun c : RawSchurInterval =>
    decide (c.lo < e ∧ e < c.hi) && c.check A a upper

theorem checkCodeAt_sound {A : RationalTrigTensor} {a upper e : ℚ} {n : ℕ}
    {c : RawSchurInterval} (h : checkCodeAt A a upper e n = some c) :
    (c.lo < e ∧ e < c.hi) ∧ c.check A a upper = true := by
  have hc := (Option.filter_eq_some_iff.mp h).2
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc

theorem checkCodeAt_of_check {A : RationalTrigTensor} {a upper e : ℚ} {c : RawSchurInterval}
    (hlo : c.lo < e) (hhi : e < c.hi) (hc : c.check A a upper = true) :
    checkCodeAt A a upper e (Encodable.encode c) = some c := by
  simp [checkCodeAt, Encodable.encodek, hlo, hhi, hc]

private theorem exists_checked_code_of_not_flat (A : RationalTrigTensor) (a upper e : ℚ) (ha : 0 < a)
    (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤
      (upper : ℝ) * (∑ i, v i ^ 2))
    (h : ¬ Flat A.toTrig.field (fourierEnergyUnit * (e : ℝ))) :
    ∃ n, (checkCodeAt A a upper e n).isSome := by
  obtain ⟨fuel, c, hc⟩ := (not_flat_iff_searchAt_succeeds A a upper e ha hell hupper).mp h
  obtain ⟨⟨hlo, hhi⟩, hCheck⟩ := searchAt_sound hc
  exact ⟨Encodable.encode c, by simp [checkCodeAt_of_check hlo hhi hCheck]⟩

/-- Search until the first passing code is found. The termination proof is
erased, so execution uses only decoding, rational arithmetic and comparisons. -/
def searchAtOfNonflat (A : RationalTrigTensor) (a upper e : ℚ) (ha : 0 < a)
    (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤
      (upper : ℝ) * (∑ i, v i ^ 2))
    (h : ¬ Flat A.toTrig.field (fourierEnergyUnit * (e : ℝ))) :
    {c : RawSchurInterval // (c.lo < e ∧ e < c.hi) ∧ c.check A a upper = true} :=
  let existsCode := exists_checked_code_of_not_flat A a upper e ha hell hupper h
  let code := firstPassingCode (fun n => (checkCodeAt A a upper e n).isSome) existsCode
  let result := checkCodeAt A a upper e code.val
  let resultFound : result.isSome := code.property
  ⟨result.get resultFound, checkCodeAt_sound (Option.eq_some_of_isSome resultFound)⟩

end RawSchurInterval

end PeriodicAcoustic.RationalTrigTensor
