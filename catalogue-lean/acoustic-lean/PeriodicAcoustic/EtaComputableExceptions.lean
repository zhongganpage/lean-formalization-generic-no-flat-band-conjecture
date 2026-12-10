import PeriodicAcoustic.EtaSchurExecutableSelection

/-! A bounded-window exceptional amplitude of the literal unmatched tensor
is isolated on a rational bracket. An executable search covers the two
closed sides of that bracket and approximates the remaining point. -/

open Set Filter
open scoped Topology

namespace PeriodicAcoustic.Inertia.R159

/-- A stage window without polynomial root restrictions. Good rational
amplitudes must remain eligible for the spectral-only search. -/
def etaSpectralWindowGood (n : ℕ) (η : ℝ) : Prop :=
  |η| < 1 ∧ ∀ e ∈ Icc (0 : ℝ) ((n : ℝ)+1), ¬ Flat (etaField η) (fourierEnergyUnit*e)

/-- Check a cover of an amplitude interval by panels for the same energy
window. The open interiors of the panels must cover the closed target. -/
def etaSpectralCoverCheck (n : ℕ) (I : ℚ × ℚ) (panels : List ((ℚ × ℚ) × ℕ)) : Bool :=
  panels.all (fun p => etaSchurWindowCode n p.1 p.2) &&
    RationalOpenIntervalCover.check (panels.map Prod.fst) I.1 I.2

def etaSpectralCoverCode (n : ℕ) (I : ℚ × ℚ) (code : ℕ) : Bool :=
  match Encodable.decode (α := List ((ℚ × ℚ) × ℕ)) code with
  | none => false
  | some panels => etaSpectralCoverCheck n I panels

theorem etaSpectralCoverCode_sound {n : ℕ} {I : ℚ × ℚ} {code : ℕ}
    (h : etaSpectralCoverCode n I code = true) {η : ℝ} (hη : η ∈ Icc (I.1 : ℝ) (I.2 : ℝ)) :
    etaSpectralWindowGood n η := by
  unfold etaSpectralCoverCode at h
  split at h
  · contradiction
  next panels =>
    simp only [etaSpectralCoverCheck, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨I',hI',hηl,hηr⟩ := ((RationalOpenIntervalCover.check_iff _ _ _).mp h.2).2 η hη
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hI'
    have hη' : η ∈ Icc (p.1.1 : ℝ) (p.1.2 : ℝ) := ⟨hηl.le,hηr.le⟩
    have hs (e : ℝ) (he : e ∈ Icc (0 : ℝ) ((n : ℝ)+1)) :=
      etaSchurWindowCode_sound EtaSchurRectangleData.valid_of_check (h.1 p hp) hη' he
    have h0 : (0 : ℝ) ∈ Icc 0 ((n : ℝ)+1) := ⟨le_rfl, by positivity⟩
    exact ⟨(hs 0 h0).1,fun e he => (hs e he).2⟩

theorem exists_etaSpectralCoverCode (n : ℕ) (I : ℚ × ℚ) (hI : I.1 ≤ I.2)
    (hgood : Icc (I.1 : ℝ) (I.2 : ℝ) ⊆ {η | etaSpectralWindowGood n η}) :
    ∃ code, etaSpectralCoverCode n I code = true := by
  classical
  let Label := {p : (ℚ × ℚ) × ℕ // etaSchurWindowCode n p.1 p.2 = true}
  let J (c : Label) := Ioo (c.val.1.1 : ℝ) (c.val.1.2 : ℝ)
  have hcover : Icc (I.1 : ℝ) (I.2 : ℝ) ⊆ ⋃ c : Label, J c := by
    intro η hη
    obtain ⟨hA,hgood⟩ := hgood hη
    have hη' : η ∈ Ioo ((-1 : ℚ) : ℝ) ((1 : ℚ) : ℝ) := by
      change ((-1 : ℚ) : ℝ) < η ∧ η < ((1 : ℚ) : ℝ)
      simpa only [Rat.cast_neg, Rat.cast_one] using abs_lt.mp hA
    obtain ⟨I',panel,_,_,hI',hpanel⟩ := exists_etaSchurWindowPanel_of_local
      etaSchurRectangle_locallyComplete hA (-1) 1 hη' (etaStageWindow n) (by unfold etaStageWindow; positivity)
      (by simpa [etaStageWindow] using hgood)
    obtain ⟨code,hcode⟩ := exists_etaSchurWindowCode_of_panel hpanel
    exact mem_iUnion.mpr ⟨⟨(I',code),hcode⟩,hI'⟩
  obtain ⟨T,hT⟩ := isCompact_Icc.elim_finite_subcover J (fun _ => isOpen_Ioo) hcover
  let panels := T.toList.map Subtype.val
  have hpass : etaSpectralCoverCheck n I panels = true := by
    simp only [etaSpectralCoverCheck, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_,(RationalOpenIntervalCover.check_iff _ _ _).mpr ⟨hI,fun η hη => ?_⟩⟩
    · intro p hp
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
      exact c.property
    · obtain ⟨c,hc,hcη⟩ := mem_iUnion₂.mp (hT hη)
      exact ⟨c.val.1,List.mem_map.mpr ⟨c.val,List.mem_map.mpr ⟨c,Finset.mem_toList.mpr hc,rfl⟩,rfl⟩,hcη⟩
  exact ⟨Encodable.encode panels,by simpa [etaSpectralCoverCode,Encodable.encodek] using hpass⟩

/-- One normalized energy window in which `η` is the only exceptional
point of the rational closed bracket `J`. -/
def EtaIsolatedWindowException (n : ℕ) (J : ℚ × ℚ) (η : ℝ) : Prop :=
  η ∈ Ioo (J.1 : ℝ) (J.2 : ℝ) ∧
    (∃ e ∈ Icc (0 : ℝ) ((n : ℝ)+1), Flat (etaField η) (fourierEnergyUnit*e)) ∧
    ∀ y ∈ Icc (J.1 : ℝ) (J.2 : ℝ), y ≠ η → etaSpectralWindowGood n y

/-- An open candidate interval with spectral cover codes for its two sides. -/
abbrev EtaExceptionCandidate := (ℚ × ℚ) × ℕ × ℕ

def etaExceptionCandidateCheck (n : ℕ) (J : ℚ × ℚ) (precision : ℕ) (d : EtaExceptionCandidate) : Bool :=
  decide (J.1 ≤ d.1.1 ∧ d.1.1 < d.1.2 ∧ d.1.2 ≤ J.2 ∧ d.1.2-d.1.1 ≤ (1/2 : ℚ)^precision) &&
    etaSpectralCoverCode n (J.1,d.1.1) d.2.1 && etaSpectralCoverCode n (d.1.2,J.2) d.2.2

private theorem etaExceptionCandidate_contains {n : ℕ} {J : ℚ × ℚ} {precision : ℕ} {d : EtaExceptionCandidate}
    {η : ℝ} (hη : EtaIsolatedWindowException n J η) (hpass : etaExceptionCandidateCheck n J precision d = true) :
    η ∈ Ioo (d.1.1 : ℝ) (d.1.2 : ℝ) := by
  obtain ⟨⟨_,hcL⟩,hcR⟩ := by
    simpa only [etaExceptionCandidateCheck, Bool.and_eq_true] using hpass
  obtain ⟨hJ,⟨e,he,hflat⟩,_⟩ := hη
  constructor
  · by_contra! heL
    exact (etaSpectralCoverCode_sound hcL ⟨hJ.1.le,heL⟩).2 e he hflat
  · by_contra! heR
    exact (etaSpectralCoverCode_sound hcR ⟨heR,hJ.2.le⟩).2 e he hflat

theorem exists_etaExceptionCandidate {n : ℕ} {J : ℚ × ℚ} {η : ℝ}
    (hη : EtaIsolatedWindowException n J η) (precision : ℕ) :
    ∃ d, etaExceptionCandidateCheck n J precision d = true := by
  obtain ⟨hI,_,hgood⟩ := hη
  let ε : ℝ := (1/2 : ℝ)^precision
  let δ : ℝ := min (η-(J.1 : ℝ)) (min ((J.2 : ℝ)-η) (ε/2))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hI.1) (lt_min (sub_pos.mpr hI.2) (by positivity))
  have hδL : δ ≤ η-(J.1 : ℝ) := min_le_left _ _
  have hδR : δ ≤ (J.2 : ℝ)-η := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨l,hl,hlη⟩ := exists_rat_btwn (sub_lt_self η hδ)
  obtain ⟨r,hηr,hr⟩ := exists_rat_btwn (lt_add_of_pos_right η hδ)
  have hJl : (J.1 : ℝ) ≤ l := by linarith
  have hrJ : (r : ℝ) ≤ J.2 := by linarith
  have hlr : (l : ℝ) < r := hlη.trans hηr
  have hwidth : (r : ℝ)-(l : ℝ) ≤ ε := by linarith only [hl,hr,hδε]
  have hwidth' : ((r-l : ℚ) : ℝ) ≤ (((1/2 : ℚ)^precision : ℚ) : ℝ) := by
    push_cast
    exact hwidth
  have hwidthq : r-l ≤ (1/2 : ℚ)^precision := Rat.cast_le.mp hwidth'
  have hgoodL : Icc (J.1 : ℝ) (l : ℝ) ⊆ {y | etaSpectralWindowGood n y} := fun y hy =>
    hgood y ⟨hy.1,hy.2.trans (hlη.trans hI.2).le⟩ (ne_of_lt (hy.2.trans_lt hlη))
  have hgoodR : Icc (r : ℝ) (J.2 : ℝ) ⊆ {y | etaSpectralWindowGood n y} := fun y hy =>
    hgood y ⟨(hI.1.trans hηr).le.trans hy.1,hy.2⟩ (ne_of_gt (hηr.trans_le hy.1))
  obtain ⟨dL,hdL⟩ := exists_etaSpectralCoverCode n (J.1,l) (by exact_mod_cast hJl) hgoodL
  obtain ⟨dR,hdR⟩ := exists_etaSpectralCoverCode n (r,J.2) (by exact_mod_cast hrJ) hgoodR
  refine ⟨((l,r),dL,dR),?_⟩
  simp only [etaExceptionCandidateCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨by exact_mod_cast hJl, by exact_mod_cast hlr, by exact_mod_cast hrJ, hwidthq⟩,hdL⟩,hdR⟩

def etaExceptionCode (n : ℕ) (J : ℚ × ℚ) (precision code : ℕ) : Option EtaExceptionCandidate :=
  (Encodable.decode code).filter (etaExceptionCandidateCheck n J precision)

theorem exists_etaExceptionCode {n : ℕ} {J : ℚ × ℚ} {η : ℝ} (hη : EtaIsolatedWindowException n J η)
    (precision : ℕ) : ∃ code, (etaExceptionCode n J precision code).isSome := by
  obtain ⟨d,hd⟩ := exists_etaExceptionCandidate hη precision
  exact ⟨Encodable.encode d,by simp [etaExceptionCode,Encodable.encodek,hd]⟩

private def etaExceptionSearch (n : ℕ) (J : ℚ × ℚ) (precision : ℕ)
    (h : ∃ code, (etaExceptionCode n J precision code).isSome) :
    {d : EtaExceptionCandidate // etaExceptionCandidateCheck n J precision d = true} :=
  let found := firstPassingCode (fun code => (etaExceptionCode n J precision code).isSome) h
  let result := etaExceptionCode n J precision found.1
  let hresult : result.isSome := found.2
  ⟨result.get hresult, (Option.filter_eq_some_iff.mp (Option.eq_some_of_isSome hresult)).2⟩

/-- Compute the isolated exceptional amplitude to the requested precision.
Only the window and rational bracket affect evaluation. The proof of
termination is erased by the compiler. -/
def etaIsolatedExceptionApprox (n : ℕ) (J : ℚ × ℚ)
    (h : ∀ precision, ∃ code, (etaExceptionCode n J precision code).isSome) (precision : ℕ) : ℚ :=
  let d := (etaExceptionSearch n J precision (h precision)).val
  (d.1.1+d.1.2)/2

theorem etaIsolatedExceptionApprox_spec (n : ℕ) (J : ℚ × ℚ)
    (h : ∀ precision, ∃ code, (etaExceptionCode n J precision code).isSome)
    {η : ℝ} (hη : EtaIsolatedWindowException n J η) (precision : ℕ) :
    |(etaIsolatedExceptionApprox n J h precision : ℝ)-η| ≤ (1/2 : ℝ)^precision := by
  let d := etaExceptionSearch n J precision (h precision)
  obtain ⟨hl,hr⟩ := etaExceptionCandidate_contains hη d.property
  have hcheck := d.property
  simp only [etaExceptionCandidateCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have hwidth : (d.val.1.2 : ℝ)-(d.val.1.1 : ℝ) ≤ (1/2 : ℝ)^precision := by
    have h : ((d.val.1.2-d.val.1.1 : ℚ) : ℝ) ≤ (((1/2 : ℚ)^precision : ℚ) : ℝ) :=
      Rat.cast_le.mpr hcheck.1.1.2.2.2
    push_cast at h
    exact h
  change |((((d.val.1.1+d.val.1.2)/2 : ℚ) : ℝ))-η| ≤ (1/2 : ℝ)^precision
  push_cast
  exact (abs_le.mpr ⟨by linarith,by linarith⟩).trans hwidth

/-- Bounded-window finiteness isolates any given flat amplitude in
some rational closed bracket, with an integer energy ceiling. -/
theorem exists_etaIsolatedWindowException_of_flat (hanchor : NoFlatOn Class49.tensor.field univ)
    {η E : ℝ} (hη : |η| < 1) (hflat : Flat (etaField η) E) :
    ∃ n J, EtaIsolatedWindowException n J η := by
  have hfloor : 0 < min (1/50 : ℝ) (1-|η|) := lt_min (by norm_num) (sub_pos.mpr hη)
  have hE₀ := present_nonneg hfloor.le (etaField_bounded η) (etaField_elliptic η) (hflat 0)
  let e := E/fourierEnergyUnit
  have he₀ : 0 ≤ e := div_nonneg hE₀ fourierEnergyUnit_pos.le
  have hE : fourierEnergyUnit*e = E := by
    dsimp [e]
    rw [mul_comm,div_mul_cancel₀ _ fourierEnergyUnit_pos.ne']
  obtain ⟨n,hen⟩ := exists_nat_ge e
  let H := fourierEnergyUnit*((n : ℝ)+1)
  obtain ⟨a,ha,hax⟩ := exists_rat_btwn (abs_lt.mp hη).1
  obtain ⟨b,hxb,hb⟩ := exists_rat_btwn (abs_lt.mp hη).2
  have hadm : Icc (a : ℝ) (b : ℝ) ⊆ {y : ℝ | |y| < 1} := fun y hy =>
    abs_lt.mpr ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩
  let S := {y ∈ Icc (a : ℝ) (b : ℝ) | ¬ NoFlatOn (etaField y) (Iic H)}
  have hS : S.Finite := (etaField_generic_of_class49_noFlat hanchor).2 a b H hadm
  let U := Ioo (a : ℝ) (b : ℝ) ∩ (S \ {η})ᶜ
  have hU : IsOpen U := isOpen_Ioo.inter (hS.sdiff.isClosed.isOpen_compl)
  have hηU : η ∈ U := ⟨⟨hax,hxb⟩,by simp⟩
  obtain ⟨l,r,hηlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hηU)
  obtain ⟨l',hl',hl'η⟩ := exists_rat_btwn hηlr.1
  obtain ⟨r',hηr',hr'⟩ := exists_rat_btwn hηlr.2
  refine ⟨n,(l',r'),⟨hl'η,hηr'⟩,⟨e,⟨he₀,hen.trans (le_add_of_nonneg_right zero_le_one)⟩,hE.symm ▸ hflat⟩,?_⟩
  intro y hy hne
  have hyU := hsub (show y ∈ Ioo l r from ⟨hl'.trans_le hy.1,hy.2.trans_lt hr'⟩)
  have hyK : y ∈ Icc (a : ℝ) (b : ℝ) := Ioo_subset_Icc_self hyU.1
  have hygood : NoFlatOn (etaField y) (Iic H) := by
    by_contra hbad
    exact hyU.2 ⟨⟨hyK,hbad⟩,hne⟩
  exact ⟨hadm hyK,fun t ht => (noFlatOn_iff_not_flat _ _).mp hygood _
    (mul_le_mul_of_nonneg_left ht.2 fourierEnergyUnit_pos.le)⟩

/-- An exceptional amplitude is approximated by the executable rational
search with a fixed bracket and a fixed integer energy window. -/
theorem etaFlat_exists_executable_approx (hanchor : NoFlatOn Class49.tensor.field univ)
    {η E : ℝ} (hη : |η| < 1) (hflat : Flat (etaField η) E) :
    ∃ (n : ℕ) (J : ℚ × ℚ) (termination : ∀ precision, ∃ code, (etaExceptionCode n J precision code).isSome),
      ∀ precision, |(etaIsolatedExceptionApprox n J termination precision : ℝ)-η| ≤ (1/2 : ℝ)^precision := by
  obtain ⟨n,J,hisolated⟩ := exists_etaIsolatedWindowException_of_flat hanchor hη hflat
  let termination := exists_etaExceptionCode hisolated
  exact ⟨n,J,termination,fun precision => etaIsolatedExceptionApprox_spec n J termination hisolated precision⟩

/-- It is sufficient to rule out description by the single executable
exception-search algorithm on all rational parameters. -/
theorem etaField_noFlat_of_no_exception_approx (hanchor : NoFlatOn Class49.tensor.field univ)
    {η : ℝ} (hη : |η| < 1)
    (h : ¬ ∃ (n : ℕ) (J : ℚ × ℚ) (termination : ∀ precision, ∃ code, (etaExceptionCode n J precision code).isSome),
      ∀ precision, |(etaIsolatedExceptionApprox n J termination precision : ℝ)-η| ≤ (1/2 : ℝ)^precision) :
    NoFlatOn (etaField η) univ :=
  (noFlatOn_iff_not_flat _ _).mpr fun _ _ hflat => h (etaFlat_exists_executable_approx hanchor hη hflat)

end PeriodicAcoustic.Inertia.R159
