import PeriodicAcoustic.EffectiveCoefficientRandomness
import PeriodicAcoustic.RationalIntervalCoverCode

/-! From local coefficient–energy certificates to effective good windows. -/

open Set Encodable

namespace PeriodicAcoustic.EffectiveCoefficients

private theorem computable_listAll {p : ℕ → Bool} (hp : Computable p) :
    Computable (fun L : List ℕ => L.all p) := by
  let f (L : List ℕ) (m : ℕ) :=
    Nat.rec (motive := fun _ => Bool) true (fun i ih => ih && p (L.getD i 0)) m
  have hmem : Computable₂ (fun L : List ℕ => fun i : ℕ × Bool => i.2 && p (L.getD i.1 0)) :=
    (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
      (hp.comp ((Primrec.list_getD 0).to_comp.comp Computable.fst
        (Computable.fst.comp Computable.snd)))).to₂
  have hrec : Computable (fun L : List ℕ => f L L.length) :=
    Computable.nat_rec Computable.list_length (Computable.const true) hmem
  have htake (L : List ℕ) : ∀ m ≤ L.length, f L m = (L.take m).all p := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro h
      have hm : m < L.length := h
      change (f L m && p (L.getD m 0)) = (L.take (m + 1)).all p
      rw [List.take_succ_eq_append_getElem hm, List.all_append, ih (m.le_succ.trans h),
        List.getD_eq_getElem L 0 hm]
      simp
  exact hrec.of_eq fun L => by rw [htake L _ le_rfl, List.take_length]

open RationalOpenIntervalCover

variable {n : ℕ}

private def windowEnergyPass (energyCodes : ℕ → IntervalCode) (lo hi : ℕ) (L : List ℕ) : Bool :=
  checkCode (L.map energyCodes) lo hi

set_option maxHeartbeats 1500000 in
private theorem primrec_windowEnergyPass {energyCodes : ℕ → IntervalCode}
    (he : Primrec energyCodes) (lo hi : ℕ) : Primrec (windowEnergyPass energyCodes lo hi) := by
  have hmap : Primrec (fun L : List ℕ => L.map energyCodes) :=
    Primrec.list_map Primrec.id (he.comp Primrec.snd).to₂
  let payload (L : List ℕ) : List IntervalCode × ℕ × ℕ := (L.map energyCodes, lo, hi)
  have hp : Primrec payload := hmap.pair (Primrec.const (lo, hi))
  exact (primrec_checkCode.comp hp).of_eq fun _ => rfl

private def windowRegion (region : ℕ → List (Cut n)) (L : List ℕ) : Option (List (Cut n)) :=
  some (L.map region).flatten

private theorem primrec_windowRegion {region : ℕ → List (Cut n)} (hr : Primrec region) :
    Primrec (windowRegion region) := by
  have hmap : Primrec (fun L : List ℕ => L.map region) :=
    Primrec.list_map Primrec.id (hr.comp Primrec.snd).to₂
  exact Primrec.option_some.comp (Primrec.list_flatten.comp hmap)

/-- Intersect the coefficient regions of one passing finite collection
whose rational energy intervals cover the full prescribed window. -/
def windowCandidate (region : ℕ → List (Cut n)) (energy : ℕ → ℚ × ℚ)
    (pass : ℕ → Bool) (m : ℕ) (L : List ℕ) : Option (List (Cut n)) :=
  bif L.all pass && windowEnergyPass (encodeInterval ∘ energy) (encode (0 : ℚ)) (encode (m : ℚ)) L
  then windowRegion region L
  else none

theorem computable_windowCandidate {region : ℕ → List (Cut n)} {energy : ℕ → ℚ × ℚ}
    {pass : ℕ → Bool} (hr : Primrec region) (he : Primrec (encodeInterval ∘ energy))
    (hp : Computable pass) (m : ℕ) : Computable (windowCandidate region energy pass m) := by
  have henergy := (primrec_windowEnergyPass he (encode (0 : ℚ)) (encode (m : ℚ))).to_comp
  exact Computable.cond (Primrec.and.to_comp.comp (computable_listAll hp) henergy)
    (primrec_windowRegion hr).to_comp (Computable.const none)

theorem windowCandidate_eq {region : ℕ → List (Cut n)} {energy : ℕ → ℚ × ℚ}
    {pass : ℕ → Bool} (m : ℕ) (L : List ℕ) :
    windowCandidate region energy pass m L =
      if L.all pass && check (L.map energy) 0 (m : ℚ)
      then some (L.map region).flatten else none := by
  have hmap : L.map (encodeInterval ∘ energy) = (L.map energy).map encodeInterval := by
    rw [List.map_map]
  unfold windowCandidate windowEnergyPass windowRegion
  rw [hmap, checkCode_encode]
  cases (L.all pass && check (L.map energy) 0 (m : ℚ)) <;> rfl

end PeriodicAcoustic.EffectiveCoefficients

namespace PeriodicAcoustic.EffectiveCoefficients

open RationalOpenIntervalCover

/-- Enumerating sound local coefficient–energy certificates that cover each
individual good point suffices to enumerate the good coefficient vectors for
any closed bounded energy window. Rational coverage is checked exactly. -/
theorem hasEffectiveGoodWindows_of_localCertificates {n : ℕ}
    (P : (Fin n → ℝ) → Field) (D : Set (Fin n → ℝ))
    (region : ℕ → List (Cut n)) (energy : ℕ → ℚ × ℚ) (pass : ℕ → Bool)
    (hr : Primrec region) (he : Primrec (encodeInterval ∘ energy)) (hp : Computable pass)
    (hsound : ∀ c, pass c = true → ∀ v ∈ openRegion (region c),
      ∀ e ∈ Ioo ((energy c).1 : ℝ) ((energy c).2 : ℝ),
        ¬ Flat (P v) (fourierEnergyUnit * e))
    (hcomplete : ∀ v ∈ D, ∀ e : ℝ, ¬ Flat (P v) (fourierEnergyUnit * e) →
      ∃ c, pass c = true ∧ v ∈ openRegion (region c) ∧
        e ∈ Ioo ((energy c).1 : ℝ) ((energy c).2 : ℝ)) :
    HasEffectiveGoodWindows P D := by
  classical
  intro m l u hbox
  let enum (k : ℕ) := windowCandidate region energy pass m (Denumerable.ofNat (List ℕ) k)
  have henum : Computable enum :=
    (computable_windowCandidate hr he hp m).comp (Computable.ofNat (List ℕ))
  refine ⟨⋃ k, listedRegion (enum k), ⟨enum, henum, rfl⟩, fun v hv => ?_⟩
  simp only [mem_iUnion]
  constructor
  · rintro ⟨k, hmem⟩ e hE
    let L := Denumerable.ofNat (List ℕ) k
    change v ∈ listedRegion (windowCandidate region energy pass m L) at hmem
    rw [windowCandidate_eq] at hmem
    split at hmem
    next hpass =>
      obtain ⟨hall, hcover⟩ : L.all pass = true ∧ check (L.map energy) 0 (m : ℚ) = true := by
        simpa only [Bool.and_eq_true] using hpass
      change v ∈ openRegion (L.map region).flatten at hmem
      have hE' : e ∈ Icc ((0 : ℚ) : ℝ) ((m : ℚ) : ℝ) := by exact_mod_cast hE
      obtain ⟨span, hspan, hlo, hhi⟩ := ((check_iff _ _ _).mp hcover).2 e hE'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hspan
      exact hsound c (List.all_eq_true.mp hall _ hc) v
        (fun b hb => hmem b (List.mem_flatten.mpr ⟨region c, List.mem_map.mpr ⟨c, hc, rfl⟩, hb⟩))
        e ⟨hlo, hhi⟩
    next =>
      change False at hmem
      exact hmem.elim
  · intro hgood
    let C := {c : ℕ // pass c = true ∧ v ∈ openRegion (region c)}
    let U (c : C) := Ioo ((energy c).1 : ℝ) ((energy c).2 : ℝ)
    have hcover : Icc (0 : ℝ) m ⊆ ⋃ c, U c := by
      intro e he
      obtain ⟨c, hc, hregion, hec⟩ := hcomplete v (hbox hv) e (hgood e he)
      exact mem_iUnion.mpr ⟨⟨c, hc, hregion⟩, hec⟩
    obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) hcover
    let L := T.toList.map Subtype.val
    have hL (c : ℕ) (hc : c ∈ L) : pass c = true ∧ v ∈ openRegion (region c) := by
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
      exact d.2
    have hall : L.all pass = true := List.all_eq_true.mpr fun c hc => (hL c hc).1
    have hcheck : check (L.map energy) 0 (m : ℚ) = true := by
      apply (check_iff _ _ _).mpr
      refine ⟨by positivity, fun e he => ?_⟩
      have he' : e ∈ Icc (0 : ℝ) (m : ℝ) := by exact_mod_cast he
      obtain ⟨c, hc, hce⟩ := mem_iUnion₂.mp (hT he')
      exact ⟨energy c, List.mem_map.mpr ⟨c.1, List.mem_map.mpr
        ⟨c, Finset.mem_toList.mpr hc, rfl⟩, rfl⟩, hce.1, hce.2⟩
    refine ⟨encode L, ?_⟩
    change v ∈ listedRegion (windowCandidate region energy pass m (Denumerable.ofNat (List ℕ) (encode L)))
    rw [Denumerable.ofNat_encode, windowCandidate_eq, hall, hcheck]
    change v ∈ openRegion (L.map region).flatten
    intro b hb
    obtain ⟨R, hR, hbR⟩ := List.mem_flatten.mp hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hR
    exact (hL c hc).2 b hbR

end PeriodicAcoustic.EffectiveCoefficients

namespace PeriodicAcoustic.FourierArrayFamily

open EffectiveCoefficients RationalOpenIntervalCover

/-- Finite local spectra certificates enumerate bounded good windows for
a fixed-mean Fourier family. -/
theorem hasEffectiveGoodWindows_of_localCertificates {n : ℕ} (F : FourierArrayFamily (Fin n))
    (region : ℕ → List (Cut n)) (energy : ℕ → ℚ × ℚ) (pass : ℕ → Bool)
    (hr : Primrec region) (he : Primrec (encodeInterval ∘ energy)) (hp : Computable pass)
    (hsound : ∀ c, pass c = true → ∀ v ∈ openRegion (region c),
      ∀ e ∈ Ioo ((energy c).1 : ℝ) ((energy c).2 : ℝ),
        ¬ Flat (F.tensor v).field (fourierEnergyUnit * e))
    (hcomplete : ∀ v ∈ F.admissible, ∀ e : ℝ, ¬ Flat (F.tensor v).field (fourierEnergyUnit * e) →
      ∃ c, pass c = true ∧ v ∈ openRegion (region c) ∧
        e ∈ Ioo ((energy c).1 : ℝ) ((energy c).2 : ℝ)) :
    F.HasEffectiveGoodWindows :=
  EffectiveCoefficients.hasEffectiveGoodWindows_of_localCertificates (fun v => (F.tensor v).field)
    F.admissible region energy pass hr he hp hsound hcomplete

end PeriodicAcoustic.FourierArrayFamily
