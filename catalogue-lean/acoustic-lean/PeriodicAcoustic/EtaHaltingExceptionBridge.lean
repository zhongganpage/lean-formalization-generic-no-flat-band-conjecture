import PeriodicAcoustic.EtaHaltingAmplitude

/-! Reduction of the constructive Class 120 exception search to the single
finite-checker computability obligation in Mathlib's machine model. -/

noncomputable section

open Encodable Set

namespace PeriodicAcoustic.Inertia.R159

/-- Accept exactly the passing exception searches with canonical code. -/
def etaCanonicalExceptionCheck (n : ℕ) (J : ℚ × ℚ) (precision code : ℕ) : Bool :=
  (etaExceptionCode n J precision code).any fun d => encode d == code

private theorem etaCanonicalExceptionCheck_iff (n : ℕ) (J : ℚ × ℚ) (precision code : ℕ) :
    etaCanonicalExceptionCheck n J precision code = true ↔
      ∃ d, etaExceptionCandidateCheck n J precision d = true ∧ encode d = code := by
  constructor
  · intro h
    unfold etaCanonicalExceptionCheck at h
    cases hh : etaExceptionCode n J precision code with
    | none => simp [hh] at h
    | some d =>
      have hd := (Option.filter_eq_some_iff.mp (by simpa [etaExceptionCode] using hh)).2
      exact ⟨d,hd,by simpa [hh] using h⟩
  · rintro ⟨d,hd,rfl⟩
    simp [etaCanonicalExceptionCheck,etaExceptionCode,Encodable.encodek,hd]

private def nameFromRationalCode (c : ℕ) : ℕ × ℕ :=
  (bif c.unpair.1.bodd then 0 else c.unpair.1.div2,c.unpair.2-1)

private def nameFromExceptionCode (c : ℕ) : ℕ × ℕ := nameFromRationalCode c.unpair.1.unpair.1

private theorem nameFromRationalCode_eq (q : ℚ) :
    nameFromRationalCode (encode q) = (q.num.toNat,q.den-1) := by
  have h : (encode q).unpair = (encode q.num,q.den) := by
    change (Nat.pair (encode q.num) q.den).unpair = _
    exact Nat.unpair_pair _ _
  unfold nameFromRationalCode
  rw [h]
  congr 1
  cases hq : q.num with
  | ofNat k =>
    change (bif (2*k).bodd then 0 else (2*k).div2) = k
    rw [Nat.div2_val]
    simp
  | negSucc k =>
    change (bif (2*k+1).bodd then 0 else (2*k+1).div2) = 0
    simp

private theorem nameFromExceptionCode_eq (d : EtaExceptionCandidate) :
    nameFromExceptionCode (encode d) = (d.1.1.num.toNat,d.1.1.den-1) := by
  obtain ⟨⟨l,r⟩,m,k⟩ := d
  simp only [nameFromExceptionCode,Encodable.encode_prod_val,Nat.unpair_pair]
  exact nameFromRationalCode_eq l

private theorem nameFromExceptionCode_computable : Computable nameFromExceptionCode := by
  have hi : Computable fun c : ℕ => c.unpair.1.unpair.1 :=
    (Computable.fst.comp Computable.unpair).comp (Computable.fst.comp Computable.unpair)
  have hnum : Computable fun c : ℕ => c.unpair.1 := Computable.fst.comp Computable.unpair
  have hden : Computable fun c : ℕ => c.unpair.2 := Computable.snd.comp Computable.unpair
  have hpos : Computable (fun c : ℕ => bif c.unpair.1.bodd then 0 else c.unpair.1.div2) :=
    Computable.cond (Computable.nat_bodd.comp hnum) (Computable.const 0) (Computable.nat_div2.comp hnum)
  exact (hpos.pair (Primrec.nat_sub.to_comp.comp hden (Computable.const 1))).comp hi

private theorem rationalNameValue_mk (q : ℚ) (hq : 0 ≤ q) :
    rationalNameValue (q.num.toNat,q.den-1) = q := by
  have hn := Rat.num_nonneg.mpr hq
  have hd : q.den-1+1 = q.den := Nat.sub_add_cancel q.den_pos
  have hd' : ((q.den-1 : ℕ) : ℝ)+1 = q.den := by exact_mod_cast hd
  change ((q.num.toNat : ℕ) : ℝ)/(((q.den-1 : ℕ) : ℝ)+1) = q
  rw [hd',Rat.cast_def,← Int.cast_natCast,Int.toNat_of_nonneg hn]

private theorem etaExceptionCandidate_lower_spec {n : ℕ} {J : ℚ × ℚ} {η : ℝ}
    (hη : EtaIsolatedWindowException n J η) (precision : ℕ) {d : EtaExceptionCandidate}
    (hpass : etaExceptionCandidateCheck n J precision d = true) :
    |(d.1.1 : ℝ)-η| ≤ (1/2 : ℝ)^precision := by
  obtain ⟨⟨⟨hJ,hab,hRJ,hwidth⟩,hcL⟩,hcR⟩ := by
    simpa only [etaExceptionCandidateCheck,Bool.and_eq_true,decide_eq_true_eq] using hpass
  obtain ⟨hJη,⟨e,he,hflat⟩,_⟩ := hη
  have hlo : (d.1.1 : ℝ) < η := by
    by_contra! ha
    exact (etaSpectralCoverCode_sound hcL ⟨hJη.1.le,ha⟩).2 e he hflat
  have hhi : η < (d.1.2 : ℝ) := by
    by_contra! hb
    exact (etaSpectralCoverCode_sound hcR ⟨hb,hJη.2.le⟩).2 e he hflat
  have hw : (d.1.2 : ℝ)-(d.1.1 : ℝ) ≤ (1/2 : ℝ)^precision := by
    have hw' : ((d.1.2-d.1.1 : ℚ) : ℝ) ≤ (((1/2 : ℚ)^precision : ℚ) : ℝ) := Rat.cast_le.mpr hwidth
    push_cast at hw'
    exact hw'
  rw [abs_of_nonpos (sub_nonpos.mpr hlo.le)]
  linarith only [hhi,hw]

/-- Once the finite canonical checker is placed in the partial recursive
model, the outer search and the decoded rational name are computable. -/
theorem hasComputableRationalName_of_etaIsolatedWindowException
    {n : ℕ} {J : ℚ × ℚ} {η : ℝ} (hη₀ : 1/4 ≤ η)
    (hη : EtaIsolatedWindowException n J η)
    (hcheck : ComputablePred (fun p : ℕ × ℕ => etaCanonicalExceptionCheck n J p.1 p.2 = true)) :
    HasComputableRationalName η := by
  have hE (precision : ℕ) : ∃ c, etaCanonicalExceptionCheck n J precision c = true := by
    obtain ⟨d,hd⟩ := exists_etaExceptionCandidate hη precision
    exact ⟨encode d,(etaCanonicalExceptionCheck_iff _ _ _ _).mpr ⟨d,hd,rfl⟩⟩
  have hc : Computable (fun precision => Nat.find (hE precision)) := Computable.find hcheck hE
  let f (p : ℕ) := nameFromExceptionCode (Nat.find (hE (p+4)))
  have hprecision : Computable (fun p : ℕ => p+4) :=
    (Primrec.nat_add.comp Primrec.id (Primrec.const 4)).to_comp
  refine ⟨f,nameFromExceptionCode_computable.comp (hc.comp hprecision),?_⟩
  intro p
  let c := Nat.find (hE (p+4))
  have ht : etaCanonicalExceptionCheck n J (p+4) c = true := Nat.find_spec (hE (p+4))
  obtain ⟨d,hd,hcode⟩ := (etaCanonicalExceptionCheck_iff _ _ _ _).mp ht
  have hl := etaExceptionCandidate_lower_spec hη (p+4) hd
  have hscale : (1/2 : ℝ)^(p+4) ≤ (1/16) := by
    have hp : (1/2 : ℝ)^p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_add]
    norm_num
    linarith only [hp]
  have hnonneg : 0 ≤ d.1.1 := by
    have hx : 0 ≤ (d.1.1 : ℝ) := by linarith only [hη₀,(abs_le.mp hl).1,hscale]
    exact_mod_cast hx
  change |rationalNameValue (nameFromExceptionCode c)-η| ≤ (1/2 : ℝ)^p
  rw [← hcode,nameFromExceptionCode_eq,rationalNameValue_mk _ hnonneg]
  exact hl.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

/-- Class 120's explicit amplitude has no flat energies once the Class 49
anchor and the finite checker's arithmetized computability are supplied. -/
theorem etaHalting_noFlat_of_finiteChecker_computable
    (hanchor : NoFlatOn Class49.tensor.field univ)
    (hcheck : ∀ n J, ComputablePred (fun p : ℕ × ℕ => etaCanonicalExceptionCheck n J p.1 p.2 = true)) :
    NoFlatOn (etaField etaHalting) univ := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E _ hflat
  have hη : |etaHalting| < 1 := abs_lt.mpr ⟨by linarith only [etaHalting_mem.1],by linarith only [etaHalting_mem.2]⟩
  obtain ⟨n,J,hisolated⟩ := exists_etaIsolatedWindowException_of_flat hanchor hη hflat
  exact etaHalting_noComputableRationalName
    (hasComputableRationalName_of_etaIsolatedWindowException etaHalting_mem.1 hisolated (hcheck n J))

end PeriodicAcoustic.Inertia.R159
