import PeriodicAcoustic.EtaExceptionModelCode

/-! Class 120 for every prescribed signed amplitude in the elliptic
interval of the literal unmatched family. -/

namespace PeriodicAcoustic.Inertia.R159

open Encodable Set
open RationalOpenIntervalCover (encodeInterval)

/-- A rational represented by the standard signed numerator code and the
positive denominator minus one. -/
noncomputable def signedRationalNameValue (p : ℕ × ℕ) : ℝ :=
  (Denumerable.ofNat ℤ p.1 : ℝ)/((p.2 : ℝ)+1)

/-- Rational approximability at arbitrary binary precision in Mathlib's
machine model, allowing signed amplitudes and approximants. -/
def HasComputableSignedRationalName (x : ℝ) : Prop :=
  ∃ f : ℕ → ℕ × ℕ, Computable f ∧ ∀ n, |signedRationalNameValue (f n)-x| ≤ (1/2 : ℝ)^n

private def encodeNonnegativeName (p : ℕ × ℕ) : ℕ × ℕ := (2*p.1,p.2)

private theorem computable_encodeNonnegativeName : Computable encodeNonnegativeName :=
  ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst).pair Primrec.snd).to_comp

private theorem signedRationalNameValue_encodeNonnegative (p : ℕ × ℕ) :
    signedRationalNameValue (encodeNonnegativeName p) = rationalNameValue p := by
  change (Denumerable.ofNat ℤ (encode (p.1 : ℤ)) : ℝ)/((p.2 : ℝ)+1) = _
  rw [Denumerable.ofNat_encode,Int.cast_natCast]
  rfl

theorem HasComputableRationalName.toSigned {x : ℝ} (h : HasComputableRationalName x) :
    HasComputableSignedRationalName x := by
  obtain ⟨f,hf,hferr⟩ := h
  exact ⟨encodeNonnegativeName ∘ f,computable_encodeNonnegativeName.comp hf,fun n => by
    simpa only [Function.comp_apply,signedRationalNameValue_encodeNonnegative] using hferr n⟩

private def clipNegativeName (p : ℕ × ℕ) : ℕ × ℕ :=
  (bif p.1.bodd then 0 else p.1.div2,p.2)

private theorem computable_clipNegativeName : Computable clipNegativeName :=
  ((Primrec.cond (Primrec.nat_bodd.comp Primrec.fst) (Primrec.const 0)
    (Primrec.nat_div2.comp Primrec.fst)).pair Primrec.snd).to_comp

private theorem clipNegativeName_value (p : ℕ × ℕ) :
    rationalNameValue (clipNegativeName p) = max (signedRationalNameValue p) 0 := by
  obtain ⟨c,d⟩ := p
  let z := Denumerable.ofNat ℤ c
  have h : encode z = c := Denumerable.encode_ofNat c
  rw [← h]
  cases z with
  | ofNat n =>
    change ((bif (2*n).bodd then 0 else (2*n).div2 : ℕ) : ℝ)/((d : ℝ)+1) =
      max ((Denumerable.ofNat ℤ (encode (n : ℤ)) : ℝ)/((d : ℝ)+1)) 0
    rw [Denumerable.ofNat_encode,Int.cast_natCast,max_eq_left (by positivity),Nat.div2_val]
    simp
  | negSucc n =>
    change ((bif (2*n+1).bodd then 0 else (2*n+1).div2 : ℕ) : ℝ)/((d : ℝ)+1) =
      max ((Denumerable.ofNat ℤ (encode (Int.negSucc n)) : ℝ)/((d : ℝ)+1)) 0
    rw [Denumerable.ofNat_encode,max_eq_right (div_nonpos_of_nonpos_of_nonneg (by norm_cast; omega) (by positivity))]
    simp

theorem HasComputableSignedRationalName.toNonnegative {x : ℝ} (hx : 0 ≤ x)
    (h : HasComputableSignedRationalName x) : HasComputableRationalName x := by
  obtain ⟨f,hf,hferr⟩ := h
  refine ⟨clipNegativeName ∘ f,computable_clipNegativeName.comp hf,fun n => ?_⟩
  change |rationalNameValue (clipNegativeName (f n))-x| ≤ _
  rw [clipNegativeName_value]
  let y := signedRationalNameValue (f n)
  change |max y 0-x| ≤ _
  by_cases hy : 0 ≤ y
  · rw [max_eq_left hy]
    exact hferr n
  · rw [max_eq_right (le_of_not_ge hy),zero_sub,abs_neg,abs_of_nonneg hx]
    have hxy : y ≤ x := (le_of_not_ge hy).trans hx
    calc
      x ≤ |y-x| := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; linarith only [le_of_not_ge hy]
      _ ≤ _ := hferr n

theorem hasComputableSignedRationalName_iff_nonnegative {x : ℝ} (hx : 0 ≤ x) :
    HasComputableSignedRationalName x ↔ HasComputableRationalName x :=
  ⟨HasComputableSignedRationalName.toNonnegative hx,HasComputableRationalName.toSigned⟩

theorem etaHalting_noComputableSignedRationalName : ¬ HasComputableSignedRationalName etaHalting :=
  fun h => etaHalting_noComputableRationalName (h.toNonnegative (by linarith only [etaHalting_mem.1]))

private def signedLowerName (c : ℕ) : ℕ × ℕ :=
  let q := c.unpair.1.unpair.1.unpair
  (q.1,q.2-1)

private theorem computable_signedLowerName : Computable signedLowerName := by
  have h₀ : Primrec (fun c : ℕ => c.unpair.1) := Primrec.fst.comp Primrec.unpair
  have hq := Primrec.unpair.comp (h₀.comp h₀)
  exact ((Primrec.fst.comp hq).pair
    (Primrec.nat_sub.comp (Primrec.snd.comp hq) (Primrec.const 1))).to_comp

private theorem signedLowerName_encode (d : EtaExceptionCandidate) :
    signedLowerName (encode d) = (encode d.1.1.num,d.1.1.den-1) := by
  obtain ⟨⟨l,r⟩,a,b⟩ := d
  have hl : (encode l).unpair = (encode l.num,l.den) := by
    change (Nat.pair (encode l.num) l.den).unpair = _
    exact Nat.unpair_pair _ _
  simp only [signedLowerName,encode_prod_val,Nat.unpair_pair,hl]

private theorem signedRationalNameValue_rat (q : ℚ) :
    signedRationalNameValue (encode q.num,q.den-1) = (q : ℝ) := by
  have hd : q.den-1+1 = q.den := Nat.sub_add_cancel q.den_pos
  have hd' : ((q.den-1 : ℕ) : ℝ)+1 = q.den := by exact_mod_cast hd
  change (Denumerable.ofNat ℤ (encode q.num) : ℝ)/(((q.den-1 : ℕ) : ℝ)+1) = (q : ℝ)
  rw [Denumerable.ofNat_encode,hd',Rat.cast_def]

private theorem etaCanonicalExceptionCheck_witness {n p c : ℕ} {J : ℚ × ℚ}
    (h : etaCanonicalExceptionCheck n J p c = true) :
    ∃ d, etaExceptionCandidateCheck n J p d = true ∧ encode d = c := by
  unfold etaCanonicalExceptionCheck at h
  cases hcode : etaExceptionCode n J p c with
  | none => simp [hcode] at h
  | some d =>
    have hp := (Option.filter_eq_some_iff.mp (show (decode c).filter _ = some d from hcode)).2
    exact ⟨d,hp,by simpa [hcode] using h⟩

private theorem signedLower_error_of_canonicalCheck {n p c : ℕ} {J : ℚ × ℚ} {η : ℝ}
    (hη : EtaIsolatedWindowException n J η) (hc : etaCanonicalExceptionCheck n J p c = true) :
    |signedRationalNameValue (signedLowerName c)-η| ≤ (1/2 : ℝ)^p := by
  obtain ⟨d,hd,he⟩ := etaCanonicalExceptionCheck_witness hc
  obtain ⟨⟨⟨_,_,_,hwidth⟩,hcL⟩,hcR⟩ := by
    simpa only [etaExceptionCandidateCheck,Bool.and_eq_true,decide_eq_true_eq] using hd
  obtain ⟨hJη,⟨e,heI,hflat⟩,_⟩ := hη
  have hlo : (d.1.1 : ℝ) < η := by
    by_contra! hL
    exact (etaSpectralCoverCode_sound hcL ⟨hJη.1.le,hL⟩).2 e heI hflat
  have hhi : η < (d.1.2 : ℝ) := by
    by_contra! hR
    exact (etaSpectralCoverCode_sound hcR ⟨hR,hJη.2.le⟩).2 e heI hflat
  have hw : (d.1.2 : ℝ)-(d.1.1 : ℝ) ≤ (1/2 : ℝ)^p := by
    have hw' : ((d.1.2-d.1.1 : ℚ) : ℝ) ≤ (((1/2 : ℚ)^p : ℚ) : ℝ) := Rat.cast_le.mpr hwidth
    push_cast at hw'
    exact hw'
  rw [← he,signedLowerName_encode,signedRationalNameValue_rat,abs_of_nonpos (sub_nonpos.mpr hlo.le)]
  linarith only [hhi,hw]

/-- The fixed isolating window and bracket produce a computable signed
rational name once their exact finite checker is computable. -/
theorem hasComputableSignedRationalName_of_etaIsolatedWindowException {n : ℕ} {J : ℚ × ℚ} {η : ℝ}
    (hη : EtaIsolatedWindowException n J η)
    (hc : ComputablePred (fun p : ℕ × ℕ => etaCanonicalExceptionCheck n J p.1 p.2 = true)) :
    HasComputableSignedRationalName η := by
  have hterm (p : ℕ) : ∃ c, etaCanonicalExceptionCheck n J p c = true := by
    obtain ⟨d,hd⟩ := exists_etaExceptionCandidate hη p
    exact ⟨encode d,by simp [etaCanonicalExceptionCheck,etaExceptionCode,encodek,hd]⟩
  have hfind : Computable (fun p => Nat.find (hterm p)) := Computable.find hc hterm
  exact ⟨fun p => signedLowerName (Nat.find (hterm p)),computable_signedLowerName.comp hfind,
    fun p => signedLower_error_of_canonicalCheck hη (Nat.find_spec (hterm p))⟩

/-- Every exceptional amplitude of the literal unmatched family has a
computable signed rational name once one rectangle checker is arithmetized. -/
theorem etaFlat_hasComputableSignedRationalName_of_rectangleCode {chk : RectanglePayloadCode → Bool}
    (hanchor : NoFlatOn Class49.tensor.field univ) (hc : Primrec chk)
    (hchk : ∀ c, chk (orderedEtaRectangleData c) = c.check) {η E : ℝ}
    (hη : |η| < 1) (hflat : Flat (etaField η) E) : HasComputableSignedRationalName η := by
  obtain ⟨n,J,hisolated⟩ := exists_etaIsolatedWindowException_of_flat hanchor hη hflat
  exact hasComputableSignedRationalName_of_etaIsolatedWindowException hisolated
    (etaCanonicalExceptionCheck_computable_of_rectangleCode hc hchk n J)

/-- Every prescribed noncomputable admissible amplitude in the literal
family is no-flat-band at all energies. -/
theorem etaField_noFlat_of_noComputableSignedRationalName_of_rectangleCode {chk : RectanglePayloadCode → Bool}
    (hanchor : NoFlatOn Class49.tensor.field univ) (hc : Primrec chk)
    (hchk : ∀ c, chk (orderedEtaRectangleData c) = c.check) {η : ℝ} (hη : |η| < 1)
    (hname : ¬ HasComputableSignedRationalName η) : NoFlatOn (etaField η) univ :=
  (noFlatOn_iff_not_flat _ _).mpr fun _ _ hflat =>
    hname (etaFlat_hasComputableSignedRationalName_of_rectangleCode hanchor hc hchk hη hflat)

end PeriodicAcoustic.Inertia.R159
