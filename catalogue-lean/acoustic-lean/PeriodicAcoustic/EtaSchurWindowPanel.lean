import PeriodicAcoustic.EtaSchurRectangleCompleteness
import PeriodicAcoustic.EtaRectangleGeometry
import PeriodicAcoustic.EtaExecutableAmplitude

/-! A finite rectangle panel checks a bounded energy window on one
amplitude interval. Finite panels of these amplitude intervals can in turn
certify an arbitrary compact amplitude interval for a measure stage. -/

open Set

namespace PeriodicAcoustic.Inertia.R159

def etaSchurWindowPanelCheck (I J : ℚ × ℚ) (panel : List EtaSchurRectangleData) : Bool :=
  panel.all EtaSchurRectangleData.check &&
    EtaRationalRectangle.windowCheck (panel.map EtaSchurRectangleData.box) I J

theorem etaSchurWindowPanel_sound
    (certSound : ∀ c : EtaSchurRectangleData, c.check = true → c.box.Valid)
    {I J : ℚ × ℚ} {panel : List EtaSchurRectangleData}
    (h : etaSchurWindowPanelCheck I J panel = true) {η e : ℝ}
    (hη : η ∈ Icc (I.1 : ℝ) (I.2 : ℝ)) (he : e ∈ Icc (J.1 : ℝ) (J.2 : ℝ)) :
    |η| < 1 ∧ ¬ Flat (etaField η) (fourierEnergyUnit*e) := by
  simp only [etaSchurWindowPanelCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨b,hb,hbe⟩ := EtaRationalRectangle.exists_mem_interior_of_windowCheck h.2 hη he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  exact (etaField_nonflat_iff_exists_rectangle η e).mpr ⟨c.box,certSound c (h.1 c hc),hbe⟩

/-- Local completeness of the rectangle checker yields local completeness
of exact finite panels on each compact energy window. -/
theorem exists_etaSchurWindowPanel_of_local
    (localComplete : EtaSchurRectangleData.LocallyComplete)
    {η : ℝ} (hη : |η| < 1) (a b : ℚ) (hηab : η ∈ Ioo (a : ℝ) (b : ℝ))
    (J : ℚ × ℚ) (hJ : J.1 ≤ J.2)
    (hgood : ∀ e ∈ Icc (J.1 : ℝ) (J.2 : ℝ), ¬ Flat (etaField η) (fourierEnergyUnit*e)) :
    ∃ (I : ℚ × ℚ) (panel : List EtaSchurRectangleData),
      a ≤ I.1 ∧ I.2 ≤ b ∧ η ∈ Ioo (I.1 : ℝ) (I.2 : ℝ) ∧
      etaSchurWindowPanelCheck I J panel = true := by
  let Label := {c : EtaSchurRectangleData // c.check = true}
  let box (c : Label) := c.val.box
  have hcover (e : ℝ) (he : e ∈ Icc (J.1 : ℝ) (J.2 : ℝ)) : ∃ c : Label, (η,e) ∈ (box c).interior := by
    obtain ⟨c,hc,hp⟩ := localComplete η e hη (hgood e he)
    exact ⟨⟨c,hc⟩,hp⟩
  obtain ⟨I,T,hIa,hIb,hηI,hT⟩ := EtaRationalRectangle.exists_window_panel_of_pointwise
    box a b hηab J hJ hcover
  refine ⟨I,T.map Subtype.val,hIa,hIb,hηI,?_⟩
  simp only [etaSchurWindowPanelCheck, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_,by simpa only [List.map_map, box, Function.comp_def] using hT⟩
  intro c hc
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
  exact d.property

/-- The rational normalized energy window at stage n is [0,n+1]. -/
def etaStageWindow (n : ℕ) : ℚ × ℚ := (0, (n : ℚ)+1)

/-- One code represents an exact spectral panel for the requested
amplitude interval and the current energy window. -/
def etaSchurWindowCode (n : ℕ) (I : ℚ × ℚ) (code : ℕ) : Bool :=
  match Encodable.decode (α := List EtaSchurRectangleData) code with
  | none => false
  | some panel => etaSchurWindowPanelCheck I (etaStageWindow n) panel

theorem exists_etaSchurWindowCode_of_panel {n : ℕ} {I : ℚ × ℚ} {panel : List EtaSchurRectangleData}
    (h : etaSchurWindowPanelCheck I (etaStageWindow n) panel = true) :
    ∃ code, etaSchurWindowCode n I code = true := by
  exact ⟨Encodable.encode panel,by simpa [etaSchurWindowCode,Encodable.encodek] using h⟩

theorem etaSchurWindowCode_sound
    (certSound : ∀ c : EtaSchurRectangleData, c.check = true → c.box.Valid)
    {n : ℕ} {I : ℚ × ℚ} {code : ℕ} (h : etaSchurWindowCode n I code = true)
    {η e : ℝ} (hη : η ∈ Icc (I.1 : ℝ) (I.2 : ℝ)) (he : e ∈ Icc (0 : ℝ) ((n : ℝ)+1)) :
    |η| < 1 ∧ ¬ Flat (etaField η) (fourierEnergyUnit*e) := by
  unfold etaSchurWindowCode at h
  split at h
  · contradiction
  · exact etaSchurWindowPanel_sound certSound h hη (by simpa [etaStageWindow] using he)

theorem exists_etaSchurWindowCode_of_local (hcomplete : EtaSchurRectangleData.LocallyComplete)
    (n : ℕ) {η : ℝ} (hη : η ∈ etaStageGood n)
    (a b : ℚ) (hab : η ∈ Ioo (a : ℝ) (b : ℝ)) :
    ∃ I : ℚ × ℚ, a ≤ I.1 ∧ I.2 ≤ b ∧ η ∈ Ioo (I.1 : ℝ) (I.2 : ℝ) ∧
      ∃ code, etaSchurWindowCode n I code = true := by
  obtain ⟨I,T,hIa,hIb,hI,hT⟩ := exists_etaSchurWindowPanel_of_local hcomplete hη.1 a b hab
    (etaStageWindow n) (by unfold etaStageWindow; positivity) (by simpa [etaStageWindow] using hη.2.1)
  exact ⟨I,hIa,hIb,hI,exists_etaSchurWindowCode_of_panel hT⟩

/-- A stage code may contain several overlapping certified amplitude
brackets. This allows a large closed interval to be certified when a
single polynomial or spectral bound on the whole interval would be coarse. -/
def etaSchurAmplitudeCoverCheck (n : ℕ) (I : ℚ × ℚ) (panels : List ((ℚ × ℚ) × ℕ)) : Bool :=
  panels.all (fun p => etaStageTest etaSchurWindowCode n p.1 p.2) &&
    RationalOpenIntervalCover.check (panels.map Prod.fst) I.1 I.2

def etaSchurAmplitudeCoverCode (n : ℕ) (I : ℚ × ℚ) (code : ℕ) : Bool :=
  match Encodable.decode (α := List ((ℚ × ℚ) × ℕ)) code with
  | none => false
  | some panels => etaSchurAmplitudeCoverCheck n I panels

theorem etaSchurAmplitudeCoverCode_sound
    (certSound : ∀ c : EtaSchurRectangleData, c.check = true → c.box.Valid)
    {n : ℕ} {I : ℚ × ℚ} {code : ℕ} (h : etaSchurAmplitudeCoverCode n I code = true) {η : ℝ}
    (hη : η ∈ Icc (I.1 : ℝ) (I.2 : ℝ)) : η ∈ etaStageGood n := by
  unfold etaSchurAmplitudeCoverCode at h
  split at h
  · contradiction
  next panels =>
    simp only [etaSchurAmplitudeCoverCheck, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨I',hI',hηl,hηr⟩ := ((RationalOpenIntervalCover.check_iff _ _ _).mp h.2).2 η hη
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hI'
    have hc := h.1 p hp
    simp only [etaStageTest, Bool.and_eq_true] at hc
    have hη' : η ∈ Icc (p.1.1 : ℝ) (p.1.2 : ℝ) := ⟨hηl.le,hηr.le⟩
    have hs (e : ℝ) (he : e ∈ Icc (0 : ℝ) ((n : ℝ)+1)) :=
      etaSchurWindowCode_sound certSound hc.1 hη' he
    have h0 : (0 : ℝ) ∈ Icc 0 ((n : ℝ)+1) := ⟨le_rfl,by positivity⟩
    exact ⟨(hs 0 h0).1,fun e he => (hs e he).2,
      fun p hp => RationalPolynomialAvoidance.aeval_ne_zero_of_checkAll hc.2 hη' hp⟩

/-- Every compact rational interval contained in the open stage-good set
has a finite, executable amplitude-cover certificate. -/
theorem exists_etaSchurAmplitudeCoverCode_of_local (hcomplete : EtaSchurRectangleData.LocallyComplete)
    (n : ℕ) (I : ℚ × ℚ) (hI : I.1 ≤ I.2) (hgood : Icc (I.1 : ℝ) (I.2 : ℝ) ⊆ etaStageGood n) :
    ∃ code, etaSchurAmplitudeCoverCode n I code = true := by
  classical
  let Label := {p : (ℚ × ℚ) × ℕ // etaStageTest etaSchurWindowCode n p.1 p.2 = true}
  let J (c : Label) := Ioo (c.val.1.1 : ℝ) (c.val.1.2 : ℝ)
  have hcover : Icc (I.1 : ℝ) (I.2 : ℝ) ⊆ ⋃ c : Label, J c := by
    intro η hη
    have hg := hgood hη
    obtain ⟨l,r,_,hlη,hηr,_,hpoly⟩ := RationalPolynomialAvoidance.exists_checkAll_bracket
      (RationalPolynomialAvoidance.tests n) (le_refl (-1 : ℝ)) (le_refl (1 : ℝ))
      (abs_lt.mp hg.1).1 (abs_lt.mp hg.1).2 hg.2.2
    obtain ⟨I',hIl,hIr,hηI',code,hcode⟩ := exists_etaSchurWindowCode_of_local hcomplete n hg l r ⟨hlη,hηr⟩
    have hI' : I'.1 ≤ I'.2 := by exact_mod_cast (hηI'.1.trans hηI'.2).le
    have hpoly' := RationalPolynomialAvoidance.checkAll_of_checkAll_of_subset hpoly hIl hI' hIr
    have htest : etaStageTest etaSchurWindowCode n I' code = true := by simp [etaStageTest,hcode,hpoly']
    exact mem_iUnion.mpr ⟨⟨(I',code),htest⟩,hηI'⟩
  obtain ⟨T,hT⟩ := isCompact_Icc.elim_finite_subcover J (fun _ => isOpen_Ioo) hcover
  let panel := T.toList.map Subtype.val
  have hpass : etaSchurAmplitudeCoverCheck n I panel = true := by
    simp only [etaSchurAmplitudeCoverCheck, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_,(RationalOpenIntervalCover.check_iff _ _ _).mpr ⟨hI,?_⟩⟩
    · intro p hp
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
      exact c.property
    · intro η hη
      obtain ⟨c,hc,hcη⟩ := mem_iUnion₂.mp (hT hη)
      refine ⟨c.val.1,List.mem_map.mpr ⟨c.val,?_ ,rfl⟩,hcη⟩
      exact List.mem_map.mpr ⟨c,Finset.mem_toList.mpr hc,rfl⟩
  exact ⟨Encodable.encode panel,by simpa [etaSchurAmplitudeCoverCode,Encodable.encodek] using hpass⟩

end PeriodicAcoustic.Inertia.R159
