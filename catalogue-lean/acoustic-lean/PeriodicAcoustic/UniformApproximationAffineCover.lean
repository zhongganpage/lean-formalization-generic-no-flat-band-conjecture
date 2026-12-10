import PeriodicAcoustic.UniformApproximationInterval
import PeriodicAcoustic.EtaRectangleGeometry
import PeriodicAcoustic.EtaPrescribedNoncomputable
import PeriodicAcoustic.RationalSchurPhaseSelection

/-! Local rectangle certificates, finite panels on compact windows, and
rational search around an isolated exceptional parameter. -/

open Set Filter Encodable
open scoped Topology

namespace PeriodicAcoustic.UniformAffineCover

open Inertia.R159

variable (box : ℕ → EtaRationalRectangle) (pass : ℕ → Bool)
variable (A : ℝ → Field) (D : Set ℝ)

/-- A passing labelled rectangle lies in the admissible domain and omits
the stated energy throughout its closed parameter–energy box. -/
def Sound : Prop :=
  ∀ c, pass c = true → ∀ p ∈ (box c).rectangle,
    p.1 ∈ D ∧ ¬ Flat (A p.1) (fourierEnergyUnit*p.2)

/-- Every admissible nonflat point lies in the open interior of a passing
rectangle. -/
def LocallyComplete : Prop :=
  ∀ p : ℝ × ℝ, p.1 ∈ D → ¬ Flat (A p.1) (fourierEnergyUnit*p.2) →
    ∃ c, pass c = true ∧ p ∈ (box c).interior

def WindowGood (K : ℚ × ℚ) (s : ℝ) : Prop :=
  s ∈ D ∧ ∀ e ∈ Icc (K.1 : ℝ) (K.2 : ℝ), ¬ Flat (A s) (fourierEnergyUnit*e)

/-- Verify the individual labels and check their rational energy cover on
one common rational amplitude interval. -/
def windowPanelCheck (I K : ℚ × ℚ) (panel : List ℕ) : Bool :=
  panel.all pass && EtaRationalRectangle.windowCheck (panel.map box) I K

def windowPanelCode (I K : ℚ × ℚ) (code : ℕ) : Bool :=
  match decode (α := List ℕ) code with
  | none => false
  | some panel => windowPanelCheck box pass I K panel

theorem windowPanelCode_sound (hsound : Sound box pass A D) {I K : ℚ × ℚ} {code : ℕ}
    (h : windowPanelCode box pass I K code = true) {s : ℝ} (hs : s ∈ Icc (I.1 : ℝ) (I.2 : ℝ)) :
    WindowGood A D K s := by
  unfold windowPanelCode at h
  split at h
  · contradiction
  next panel =>
    obtain ⟨hp,hg⟩ := by simpa only [windowPanelCheck, Bool.and_eq_true, List.all_eq_true] using h
    have hPoint (e : ℝ) (he : e ∈ Icc (K.1 : ℝ) (K.2 : ℝ)) :
        s ∈ D ∧ ¬ Flat (A s) (fourierEnergyUnit*e) := by
      obtain ⟨b,hb,hbe⟩ := EtaRationalRectangle.exists_mem_interior_of_windowCheck hg hs he
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      exact hsound c (hp c hc) (s,e) ⟨⟨hbe.1.1.le,hbe.1.2.le⟩,⟨hbe.2.1.le,hbe.2.2.le⟩⟩
    have hK := ((EtaRationalRectangle.windowCheck_iff _ _ _).mp hg).2.1
    exact ⟨(hPoint K.1 ⟨le_rfl,by exact_mod_cast hK⟩).1,fun e he => (hPoint e he).2⟩

/-- A compact energy window at one good amplitude admits a checked finite
panel on a rational amplitude neighbourhood. -/
theorem exists_windowPanelCode_of_local (hcomplete : LocallyComplete box pass A D)
    {s : ℝ} {K : ℚ × ℚ} (hK : K.1 ≤ K.2) (hs : WindowGood A D K s) :
    ∃ I : ℚ × ℚ, ∃ code, s ∈ Ioo (I.1 : ℝ) (I.2 : ℝ) ∧ windowPanelCode box pass I K code = true := by
  obtain ⟨a,has⟩ := exists_rat_lt s
  obtain ⟨b,hsb⟩ := exists_rat_gt s
  let C := {c : ℕ // pass c = true}
  let f (c : C) := box c.val
  have hcover (e : ℝ) (he : e ∈ Icc (K.1 : ℝ) (K.2 : ℝ)) : ∃ c : C, (s,e) ∈ (f c).interior := by
    obtain ⟨c,hc,hp⟩ := hcomplete (s,e) hs.1 (hs.2 e he)
    exact ⟨⟨c,hc⟩,hp⟩
  obtain ⟨I,T,_,_,hsI,hI⟩ := EtaRationalRectangle.exists_window_panel_of_pointwise f a b ⟨has,hsb⟩ K hK hcover
  let panel := T.map Subtype.val
  have hpanel : windowPanelCheck box pass I K panel = true := by
    simp only [windowPanelCheck, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_,?_⟩
    · intro c hc
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
      exact d.property
    · have ht : panel.map box = T.map f := by rw [show panel = T.map Subtype.val from rfl, List.map_map]; rfl
      rw [ht]
      exact hI
  exact ⟨I,encode panel,hsI,by simpa only [windowPanelCode,encodek] using hpanel⟩

/-- A finite collection of good amplitude panels covers one whole closed
rational amplitude interval at the same energy window. -/
def amplitudeCoverCheck (I K : ℚ × ℚ) (panels : List ((ℚ × ℚ) × ℕ)) : Bool :=
  panels.all (fun p => windowPanelCode box pass p.1 K p.2) &&
    RationalOpenIntervalCover.check (panels.map Prod.fst) I.1 I.2

def amplitudeCoverCode (I K : ℚ × ℚ) (code : ℕ) : Bool :=
  match decode (α := List ((ℚ × ℚ) × ℕ)) code with
  | none => false
  | some panels => amplitudeCoverCheck box pass I K panels

theorem amplitudeCoverCode_sound (hsound : Sound box pass A D) {I K : ℚ × ℚ} {code : ℕ}
    (h : amplitudeCoverCode box pass I K code = true) {s : ℝ} (hs : s ∈ Icc (I.1 : ℝ) (I.2 : ℝ)) :
    WindowGood A D K s := by
  unfold amplitudeCoverCode at h
  split at h
  · contradiction
  next panels =>
    obtain ⟨hp,hg⟩ := by simpa only [amplitudeCoverCheck, Bool.and_eq_true, List.all_eq_true] using h
    obtain ⟨I',hI',hl,hr⟩ := ((RationalOpenIntervalCover.check_iff _ _ _).mp hg).2 s hs
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hI'
    exact windowPanelCode_sound box pass A D hsound (hp p hp') ⟨hl.le,hr.le⟩

/-- A wholly good compact amplitude interval admits a finite checked cover
of the product of that interval and the compact energy window. -/
theorem exists_amplitudeCoverCode (hcomplete : LocallyComplete box pass A D)
    {I K : ℚ × ℚ} (hI : I.1 ≤ I.2) (hK : K.1 ≤ K.2)
    (hgood : Icc (I.1 : ℝ) (I.2 : ℝ) ⊆ {s | WindowGood A D K s}) :
    ∃ code, amplitudeCoverCode box pass I K code = true := by
  classical
  let C := {p : (ℚ × ℚ) × ℕ // windowPanelCode box pass p.1 K p.2 = true}
  let U (c : C) := Ioo (c.val.1.1 : ℝ) (c.val.1.2 : ℝ)
  have hs : Icc (I.1 : ℝ) (I.2 : ℝ) ⊆ ⋃ c, U c := by
    intro s hS
    obtain ⟨I',code,hsI,hI'⟩ := exists_windowPanelCode_of_local box pass A D hcomplete hK (hgood hS)
    exact mem_iUnion.mpr ⟨⟨(I',code),hI'⟩,hsI⟩
  obtain ⟨T,hT⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) hs
  let panels := T.toList.map Subtype.val
  have hpasses : amplitudeCoverCheck box pass I K panels = true := by
    simp only [amplitudeCoverCheck,Bool.and_eq_true,List.all_eq_true]
    refine ⟨?_,(RationalOpenIntervalCover.check_iff _ _ _).mpr ⟨hI,fun s hsI => ?_⟩⟩
    · intro p hp
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
      exact c.property
    · obtain ⟨c,hc,hcs⟩ := mem_iUnion₂.mp (hT hsI)
      exact ⟨c.val.1,List.mem_map.mpr ⟨c.val,List.mem_map.mpr ⟨c,Finset.mem_toList.mpr hc,rfl⟩,rfl⟩,hcs⟩
  exact ⟨encode panels,by simpa only [amplitudeCoverCode,encodek] using hpasses⟩

/-- In the rational bracket `I`, exactly one parameter is exceptional for
the fixed normalized energy window `K`. -/
def IsolatedWindowException (I K : ℚ × ℚ) (s : ℝ) : Prop :=
  s ∈ Ioo (I.1 : ℝ) (I.2 : ℝ) ∧
    (∃ e ∈ Icc (K.1 : ℝ) (K.2 : ℝ), Flat (A s) (fourierEnergyUnit*e)) ∧
    ∀ t ∈ Icc (I.1 : ℝ) (I.2 : ℝ), t ≠ s → WindowGood A D K t

/-- Finiteness of the bad parameters on a surrounding compact bracket
gives a smaller rational bracket with just the specified exception. -/
theorem exists_isolatedWindowException_of_finite_bad {I K : ℚ × ℚ} {s : ℝ}
    (hs : s ∈ Ioo (I.1 : ℝ) (I.2 : ℝ))
    (hBad : ∃ e ∈ Icc (K.1 : ℝ) (K.2 : ℝ), Flat (A s) (fourierEnergyUnit*e))
    (hfin : {t ∈ Icc (I.1 : ℝ) (I.2 : ℝ) | ¬ WindowGood A D K t}.Finite) :
    ∃ I', IsolatedWindowException A D I' K s := by
  let S := {t ∈ Icc (I.1 : ℝ) (I.2 : ℝ) | ¬ WindowGood A D K t}
  let U := Ioo (I.1 : ℝ) (I.2 : ℝ) ∩ (S \ {s})ᶜ
  have hU : IsOpen U := isOpen_Ioo.inter (hfin.sdiff.isClosed.isOpen_compl)
  have hsU : s ∈ U := ⟨hs,by simp⟩
  obtain ⟨u,v,huv,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hsU)
  obtain ⟨l,hul,hls⟩ := exists_rat_btwn huv.1
  obtain ⟨r,hsr,hrv⟩ := exists_rat_btwn huv.2
  refine ⟨(l,r),⟨hls,hsr⟩,hBad,?_⟩
  intro t ht htne
  have htu := hsub (show t ∈ Ioo u v from ⟨hul.trans_le ht.1,ht.2.trans_lt hrv⟩)
  by_contra! hneg
  exact htu.2 ⟨⟨Ioo_subset_Icc_self htu.1,hneg⟩,htne⟩

abbrev ExceptionCandidate := (ℚ × ℚ) × ℕ × ℕ

def exceptionCandidateCheck (I K : ℚ × ℚ) (p : ℕ) (d : ExceptionCandidate) : Bool :=
  decide (I.1 ≤ d.1.1 ∧ d.1.1 < d.1.2 ∧ d.1.2 ≤ I.2 ∧ d.1.2-d.1.1 ≤ (1/2 : ℚ)^p) &&
    amplitudeCoverCode box pass (I.1,d.1.1) K d.2.1 &&
    amplitudeCoverCode box pass (d.1.2,I.2) K d.2.2

/-- The two side covers force the isolated parameter into the open gap
between them, including when one endpoint of the gap is tested. -/
theorem exceptionCandidate_contains (hsound : Sound box pass A D) {I K : ℚ × ℚ} {s : ℝ}
    (hs : IsolatedWindowException A D I K s) {p : ℕ} {d : ExceptionCandidate}
    (hd : exceptionCandidateCheck box pass I K p d = true) :
    s ∈ Ioo (d.1.1 : ℝ) (d.1.2 : ℝ) := by
  obtain ⟨⟨_,hL⟩,hR⟩ := by simpa only [exceptionCandidateCheck, Bool.and_eq_true] using hd
  obtain ⟨hI,⟨e,he,hflat⟩,_⟩ := hs
  constructor
  · by_contra! hsL
    exact (amplitudeCoverCode_sound box pass A D hsound hL ⟨hI.1.le,hsL⟩).2 e he hflat
  · by_contra! hsR
    exact (amplitudeCoverCode_sound box pass A D hsound hR ⟨hsR,hI.2.le⟩).2 e he hflat

theorem exists_exceptionCandidate (hcomplete : LocallyComplete box pass A D)
    {I K : ℚ × ℚ} {s : ℝ} (hs : IsolatedWindowException A D I K s) (p : ℕ) :
    ∃ d, exceptionCandidateCheck box pass I K p d = true := by
  obtain ⟨hI,⟨e,he,_⟩,hgood⟩ := hs
  have hK : K.1 ≤ K.2 := by exact_mod_cast he.1.trans he.2
  let ε : ℝ := (1/2 : ℝ)^p
  let δ : ℝ := min (s-(I.1 : ℝ)) (min ((I.2 : ℝ)-s) (ε/2))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hI.1) (lt_min (sub_pos.mpr hI.2) (by positivity))
  have hδL : δ ≤ s-(I.1 : ℝ) := min_le_left _ _
  have hδR : δ ≤ (I.2 : ℝ)-s := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨l,hl,hls⟩ := exists_rat_btwn (sub_lt_self s hδ)
  obtain ⟨r,hsr,hr⟩ := exists_rat_btwn (lt_add_of_pos_right s hδ)
  have hIl : (I.1 : ℝ) ≤ l := by linarith
  have hrI : (r : ℝ) ≤ I.2 := by linarith
  have hlr : (l : ℝ) < r := hls.trans hsr
  have hwidth : (r : ℝ)-(l : ℝ) ≤ ε := by linarith only [hl,hr,hδε]
  have hwidth' : ((r-l : ℚ) : ℝ) ≤ (((1/2 : ℚ)^p : ℚ) : ℝ) := by
    push_cast
    exact hwidth
  have hgoodL : Icc (I.1 : ℝ) (l : ℝ) ⊆ {t | WindowGood A D K t} := fun t ht =>
    hgood t ⟨ht.1,ht.2.trans (hls.trans hI.2).le⟩ (ne_of_lt (ht.2.trans_lt hls))
  have hgoodR : Icc (r : ℝ) (I.2 : ℝ) ⊆ {t | WindowGood A D K t} := fun t ht =>
    hgood t ⟨(hI.1.trans hsr).le.trans ht.1,ht.2⟩ (ne_of_gt (hsr.trans_le ht.1))
  obtain ⟨dL,hdL⟩ := exists_amplitudeCoverCode box pass A D hcomplete (I := (I.1,l))
    (by exact_mod_cast hIl) hK hgoodL
  obtain ⟨dR,hdR⟩ := exists_amplitudeCoverCode box pass A D hcomplete (I := (r,I.2))
    (by exact_mod_cast hrI) hK hgoodR
  refine ⟨((l,r),dL,dR),?_⟩
  simp only [exceptionCandidateCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨by exact_mod_cast hIl, by exact_mod_cast hlr, by exact_mod_cast hrI, Rat.cast_le.mp hwidth'⟩,hdL⟩,hdR⟩

private def canonicalDecodeCheck {T : Type*} [Encodable T] (check : T → Bool) (c : ℕ) : Bool :=
  match decode (α := T) c with
  | none => false
  | some d => decide (encode d = c) && check d

private theorem canonicalDecodeCheck_iff {T : Type*} [Encodable T] (check : T → Bool) (c : ℕ) :
    canonicalDecodeCheck check c = true ↔ ∃ d, encode d = c ∧ check d = true := by
  constructor
  · unfold canonicalDecodeCheck
    split
    · simp
    · intro h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨_,h⟩
  · rintro ⟨d,he,hd⟩
    rw [← he]
    simp only [canonicalDecodeCheck,encodek,Bool.and_eq_true,decide_eq_true_eq,hd,and_true]

/-- Canonical decoder for a candidate and its two nested cover codes. -/
def exceptionCodeCheck (I K : ℚ × ℚ) (p c : ℕ) : Bool :=
  canonicalDecodeCheck (exceptionCandidateCheck box pass I K p) c

theorem exceptionCodeCheck_iff (I K : ℚ × ℚ) (p c : ℕ) :
    exceptionCodeCheck box pass I K p c = true ↔
      ∃ d, encode d = c ∧ exceptionCandidateCheck box pass I K p d = true :=
  canonicalDecodeCheck_iff _ _

private def lowerEndpointName (c : ℕ) : ℕ × ℕ :=
  let q := c.unpair.1.unpair.1.unpair
  (q.1,q.2-1)

private theorem computable_lowerEndpointName : Computable lowerEndpointName := by
  have h₀ : Primrec (fun c : ℕ => c.unpair.1) := Primrec.fst.comp Primrec.unpair
  have hq := Primrec.unpair.comp (h₀.comp h₀)
  exact ((Primrec.fst.comp hq).pair
    (Primrec.nat_sub.comp (Primrec.snd.comp hq) (Primrec.const 1))).to_comp

private theorem lowerEndpointName_value (d : ExceptionCandidate) :
    signedRationalNameValue (lowerEndpointName (encode d)) = (d.1.1 : ℝ) := by
  obtain ⟨⟨l,r⟩,a,b⟩ := d
  have hl : (encode l).unpair = (encode l.num,l.den) := by
    change (Nat.pair (encode l.num) l.den).unpair = _
    exact Nat.unpair_pair _ _
  simp only [lowerEndpointName,encode_prod_val,Nat.unpair_pair,hl]
  have hd : l.den-1+1 = l.den := Nat.sub_add_cancel l.den_pos
  have hd' : ((l.den-1 : ℕ) : ℝ)+1 = (l.den : ℝ) := by exact_mod_cast hd
  change (Denumerable.ofNat ℤ (encode l.num) : ℝ)/(((l.den-1 : ℕ) : ℝ)+1) = (l : ℝ)
  rw [Denumerable.ofNat_encode,hd',Rat.cast_def]

/-- Unbounded search through natural certificate codes computes the signed
name once the Boolean checker is computable in Mathlib's machine model. -/
theorem hasComputableSignedRationalName_of_isolatedWindowException
    (hsound : Sound box pass A D) (hcomplete : LocallyComplete box pass A D)
    {I K : ℚ × ℚ} {s : ℝ} (hs : IsolatedWindowException A D I K s)
    (hc : ComputablePred (fun p : ℕ × ℕ => exceptionCodeCheck box pass I K p.1 p.2 = true)) :
    HasComputableSignedRationalName s := by
  have hterm (p : ℕ) : ∃ c, exceptionCodeCheck box pass I K p c = true := by
    obtain ⟨d,hd⟩ := exists_exceptionCandidate box pass A D hcomplete hs p
    exact ⟨encode d,(exceptionCodeCheck_iff box pass I K p _).mpr ⟨d,rfl,hd⟩⟩
  have hfind : Computable (fun p => Nat.find (hterm p)) := Computable.find hc hterm
  refine ⟨fun p => lowerEndpointName (Nat.find (hterm p)),computable_lowerEndpointName.comp hfind,fun p => ?_⟩
  obtain ⟨d,hd,hpass⟩ := (exceptionCodeCheck_iff box pass I K p _).mp (Nat.find_spec (hterm p))
  have hloc := exceptionCandidate_contains box pass A D hsound hs hpass
  simp only [exceptionCandidateCheck,Bool.and_eq_true,decide_eq_true_eq] at hpass
  have hwidth : (d.1.2 : ℝ)-(d.1.1 : ℝ) ≤ (1/2 : ℝ)^p := by
    have hw : ((d.1.2-d.1.1 : ℚ) : ℝ) ≤ (((1/2 : ℚ)^p : ℚ) : ℝ) :=
      Rat.cast_le.mpr hpass.1.1.2.2.2
    push_cast at hw
    exact hw
  change |signedRationalNameValue (lowerEndpointName (Nat.find (hterm p)))-s| ≤ (1/2 : ℝ)^p
  rw [← hd,lowerEndpointName_value,abs_of_nonpos (sub_nonpos.mpr hloc.1.le)]
  linarith only [hloc.2,hwidth]

end PeriodicAcoustic.UniformAffineCover

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.UniformAffineCover

open Inertia.R159 ComplexResidual RationalTrigTensor

attribute [local instance] circleHaarMeasureSpace

private def realGaussianPhase (q : Fin 3 → ℚ) : Fin 3 → GaussianRat :=
  fun j => QuadraticAlgebra.C (q j)

private theorem realGaussianPhase_physical (q : Fin 3 → ℚ) :
    rationalPhysicalComplexPhase (realGaussianPhase q) = fun j => (normalizedRationalRealPhase q j : ℂ) := by
  funext j
  simp [realGaussianPhase,rationalPhysicalComplexPhase,normalizedRationalRealPhase,physicalPhase]

/-- One exact rational point check, with a fixed chart and a strict
margin covering the true operator error throughout the closed box. -/
def HasRationalReference (A : ℝ → Field) (hA : ∀ s, BoundedField (A s))
    (D : Set ℝ) (b : EtaRationalRectangle) : Prop :=
  let q := realGaussianPhase b.phase
  ∃ (B : RationalTrigTensor) (a upper cap e : ℚ) (S F : Finset Index) (X : SchurTrial S F)
    (c : SchurPointWitness S) (hFS : Disjoint F S) (W : ComparableFourierWeight) (d r l ρ : ℝ),
    0 < a ∧ 0 < ρ ∧ B.schurPointPasses q a upper cap e X c = true ∧
    (∀ n ∉ S, W.weight n = fourierEnergyUnit*(rationalSharpExteriorWeight a upper cap
      (fun j => (q j).re) (fun j => (q j).im) n : ℝ)) ∧
    ‖weightedExteriorPhysicalMap W S‖ ≤ d ∧
    ‖rawTrialDifference S (X.rawRight hFS)‖ ≤ r ∧ ‖rawTrialDifference S (X.rawLeftAdjoint hFS)‖ ≤ l ∧
    (Real.sqrt fourierEnergyUnit*(c.left.bound : ℝ)+d*l*ρ)*
      (Real.sqrt fourierEnergyUnit*(c.right.bound : ℝ)+d*r*ρ) <
        fourierEnergyUnit*(c.effective.bound : ℝ)-l*r*ρ ∧
    ∀ p ∈ b.rectangle, p.1 ∈ D ∧ RealElliptic (A p.1) (a : ℝ) ∧
      (∀ x (v : Phase), ∑ i, ∑ j, A p.1 x i j*(v i*v j) ≤ (upper : ℝ)*∑ i, v i^2) ∧
      fourierEnergyUnit*p.2 ≤ fourierEnergyUnit*(cap : ℝ) ∧
      ‖complexFormPencil (A p.1) (hA p.1) (fourierEnergyUnit*p.2) (rationalPhysicalComplexPhase q) -
        complexFormPencil B.toTrig.field B.toTrig.boundedField (fourierEnergyUnit*(e : ℝ))
          (rationalPhysicalComplexPhase q)‖ ≤ ρ

set_option maxHeartbeats 2300000 in
theorem HasRationalReference.sound {A : ℝ → Field} {hA : ∀ s, BoundedField (A s)} {D : Set ℝ}
    {b : EtaRationalRectangle} (hSym : ∀ s x i j, A s x i j = A s x j i)
    (h : HasRationalReference A hA D b) (p : ℝ × ℝ) (hp : p ∈ b.rectangle) :
    p.1 ∈ D ∧ ¬ Flat (A p.1) (fourierEnergyUnit*p.2) := by
  obtain ⟨B,a,upper,cap,e,S,F,X,c,hFS,W,d,r,l,ρ,ha,_,hPass,hW,hd,hr,hl,hm,hAll⟩ := h
  obtain ⟨hpD,hEll,hUpper,hcap,hP⟩ := hAll p hp
  let q := realGaussianPhase b.phase
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hO := B.not_complexPresent_of_schurPointPasses_pencil_error q a upper cap e X c hFS W (A p.1)
    (hA p.1) (hSym p.1) hEll hUpper hW hPass (fourierEnergyUnit*p.2) hcap hP hd hr hl hm
  exact ⟨hpD, fun hflat => hO ((flat_iff_complex_persistence _ (hA p.1) _ ha' hEll _).mp hflat _)⟩

private theorem exists_rat_closed_interval_in_nhds {x : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    ∃ a b : ℚ, x ∈ Ioo (a : ℝ) (b : ℝ) ∧ Icc (a : ℝ) (b : ℝ) ⊆ U := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨a,ha,hax⟩ := exists_rat_btwn (sub_lt_self x hr)
  obtain ⟨b,hxb,hb⟩ := exists_rat_btwn (lt_add_of_pos_right x hr)
  refine ⟨a,b,⟨hax,hxb⟩,fun y hy => hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  exact ⟨by linarith only [ha,hy.1],by linarith only [hb,hy.2]⟩

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4500 in
/-- A uniformly approximable affine path, with a common positive floor on
an open parameter set, has a passing rational reference rectangle around
every nonflat point. The approximation and the trials are chosen once at
the center. -/
theorem exists_rationalReference_rectangle_of_not_flat
    (A C : Field) (hA : BoundedField A) (hC : BoundedField C)
    (D : Set ℝ) (hD : IsOpen D)
    (hSym : ∀ s x i j, affineField A C s x i j = affineField A C s x j i)
    (a upper : ℚ) (ha : 0 < a)
    (hEll : ∀ s ∈ D, RealElliptic (affineField A C s) (a : ℝ))
    (hUpper : ∀ s ∈ D, ∀ x (v : Phase),
      ∑ i, ∑ j, affineField A C s x i j * (v i*v j) ≤ (upper : ℝ)*∑ i, v i ^ 2)
    (hApprox : ∀ s ∈ D, ∀ δ > 0, ∃ B : RationalTrigTensor,
      EntrywiseUniformError B.toTrig.field (affineField A C s) δ)
    (p : ℝ × ℝ) (hp : p.1 ∈ D) (hO : ¬ Flat (affineField A C p.1) (fourierEnergyUnit*p.2)) :
    ∃ b, HasRationalReference (affineField A C) (affineField_bounded A C hA hC) D b ∧ p ∈ b.interior := by
  let path := affineField A C
  let hPath := affineField_bounded A C hA hC
  let E := fourierEnergyUnit*p.2
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  obtain ⟨q₀,hmiss⟩ := exists_rationalRealPhase_omission_of_not_flat (path p.1) (hPath p.1)
    ha' (hEll p.1 hp) E hO
  let q := realGaussianPhase q₀
  have hz : rationalPhysicalComplexPhase q = fun j => (normalizedRationalRealPhase q₀ j : ℂ) :=
    realGaussianPhase_physical q₀
  have hMiss : ¬ ComplexPresent (path p.1) (hPath p.1) E (rationalPhysicalComplexPhase q) := by
    rw [hz,complexPresent_real_iff]
    exact hmiss
  obtain ⟨cap,hcap⟩ := exists_rat_gt p.2
  have hEcap : E < fourierEnergyUnit*(cap : ℝ) := mul_lt_mul_of_pos_left hcap fourierEnergyUnit_pos
  obtain ⟨S,F,hFS,W,X,m,hW,_,hPass⟩ := exists_rationalTrial_for_omitting_field (path p.1)
    (hPath p.1) (hSym p.1) q a upper cap E ha (hEll p.1 hp) (hUpper p.1 hp) hEcap hMiss
  let d := ‖weightedExteriorPhysicalMap W S‖
  let r := ‖rawTrialDifference S (X.rawRight hFS)‖
  let l := ‖rawTrialDifference S (X.rawLeftAdjoint hFS)‖
  obtain ⟨ρ,hρ,hRef⟩ := exists_schurPoint_reference_budget_of_massWeightedPasses (path p.1) (hPath p.1)
    E q a upper cap ha X hFS W hW (d := d) (r := r) (l := l) le_rfl le_rfl le_rfl hPass
  obtain ⟨B,e,he,hNear⟩ := exists_rational_pencil_near_of_uniformApproximation (path p.1) (hPath p.1) E q cap
    hEcap (hApprox p.1 hp) (ρ/2) (by positivity)
  obtain ⟨c,hc,hm⟩ := hRef B e he.le (hNear.le.trans (by linarith))
  let P (t : ℝ × ℝ) := complexFormPencil (path t.1) (hPath t.1) (fourierEnergyUnit*t.2)
    (rationalPhysicalComplexPhase q)
  let Q := complexFormPencil B.toTrig.field B.toTrig.boundedField (fourierEnergyUnit*(e : ℝ))
    (rationalPhysicalComplexPhase q)
  have hPcont : Continuous P := by
    have heq (t : ℝ × ℝ) : P t = formPencil (path t.1) (hPath t.1) (fourierEnergyUnit*t.2)
        (normalizedRationalRealPhase q₀) := by
      simp only [P,hz,formPencil_eq_complexFormPencil]
    rw [funext heq]
    exact (continuous_parametric_formPencil path hPath (continuous_affineField_entry A C hA hC)
      (normalizedRationalRealPhase q₀)).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  let U : Set (ℝ × ℝ) := Prod.fst ⁻¹' D ∩ Prod.snd ⁻¹' Iio (cap : ℝ) ∩ {t | ‖P t-P p‖ < ρ/2}
  let G := formGraph 0 →L[ℂ] formGraph 0
  let normG := (ContinuousLinearMap.toSeminormedAddCommGroup : SeminormedAddCommGroup G).toSeminormedAddGroup
  have hnorm : Continuous (norm : G → ℝ) := @continuous_norm G normG
  have hPN : Continuous (fun t => ‖P t-P p‖) := hnorm.comp (hPcont.sub continuous_const)
  have hU : IsOpen U := ((hD.preimage continuous_fst).inter (isOpen_Iio.preimage continuous_snd)).inter
    (isOpen_lt hPN continuous_const)
  have hp₀ : ‖P p-P p‖ < ρ/2 := by
    rw [sub_self]
    exact (@norm_zero G normG).trans_lt (by positivity)
  have hpU : p ∈ U := ⟨⟨hp,hcap⟩,hp₀⟩
  obtain ⟨V,hV,Y,hY,hVY⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds hpU)
  obtain ⟨s₀,s₁,hs,hsubS⟩ := exists_rat_closed_interval_in_nhds hV
  obtain ⟨t₀,t₁,ht,hsubT⟩ := exists_rat_closed_interval_in_nhds hY
  let b : EtaRationalRectangle := ⟨s₀,s₁,t₀,t₁,q₀⟩
  have hb : b.rectangle ⊆ U := (prod_mono hsubS hsubT).trans hVY
  refine ⟨b,⟨B,a,upper,cap,e,S,F,X,c,hFS,W,d,r,l,ρ,ha,hρ,hc,hW,le_rfl,le_rfl,le_rfl,hm,?_⟩,⟨hs,ht⟩⟩
  intro t ht'
  have htU := hb ht'
  have hDP : ‖P t-Q‖ ≤ ρ := calc
    _ ≤ ‖P t-P p‖ + ‖P p-Q‖ := @norm_sub_le_norm_sub_add_norm_sub G normG (P t) (P p) Q
    _ ≤ _ := by
      have h1 : ‖P t-P p‖ < ρ/2 := htU.2
      have h2 : ‖P p-Q‖ < ρ/2 := (@norm_sub_rev G normG (P p) Q).le.trans_lt hNear
      linarith only [h1,h2]
  exact ⟨htU.1.1,hEll t.1 htU.1.1,hUpper t.1 htU.1.1,
    mul_le_mul_of_nonneg_left (show t.2 < (cap : ℝ) from htU.1.2).le fourierEnergyUnit_pos.le,hDP⟩

/-- Compactness extracts finitely many genuine rational reference
certificates from the pointwise analytic construction. -/
theorem exists_finite_rationalReference_cover
    {A : ℝ → Field} {hA : ∀ s, BoundedField (A s)} {D : Set ℝ}
    {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hlocal : ∀ p ∈ K, ∃ b, HasRationalReference A hA D b ∧ p ∈ b.interior) :
    ∃ T : List EtaRationalRectangle,
      (∀ b ∈ T, HasRationalReference A hA D b) ∧
      ∀ p ∈ K, ∃ b ∈ T, p ∈ b.interior := by
  classical
  let C := {b : EtaRationalRectangle // HasRationalReference A hA D b}
  let U (c : C) := c.val.interior
  have hU : K ⊆ ⋃ c, U c := by
    intro p hp
    obtain ⟨b,hb,hbp⟩ := hlocal p hp
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hbp⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover U (fun c => isOpen_Ioo.prod isOpen_Ioo) hU
  let L := T.toList.map Subtype.val
  refine ⟨L,?_,?_⟩
  · intro b hb
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    exact c.property
  · intro p hp
    obtain ⟨c,hc,hcp⟩ := mem_iUnion₂.mp (hT hp)
    exact ⟨c.val,List.mem_map.mpr ⟨c,Finset.mem_toList.mpr hc,rfl⟩,hcp⟩

/-- An enumeration whose passing labels agree with the analytic
certificates supplies the two interfaces needed by the coded cover. -/
theorem sound_and_locallyComplete_of_referenceEnumeration
    (box : ℕ → EtaRationalRectangle) (pass : ℕ → Bool)
    {A : ℝ → Field} {hA : ∀ s, BoundedField (A s)} {D : Set ℝ}
    (hSym : ∀ s x i j, A s x i j = A s x j i)
    (hsound : ∀ c, pass c = true → HasRationalReference A hA D (box c))
    (henum : ∀ b, HasRationalReference A hA D b → ∀ p ∈ b.interior,
      ∃ c, pass c = true ∧ p ∈ (box c).interior)
    (hlocal : ∀ p : ℝ × ℝ, p.1 ∈ D → ¬ Flat (A p.1) (fourierEnergyUnit*p.2) →
      ∃ b, HasRationalReference A hA D b ∧ p ∈ b.interior) :
    Sound box pass A D ∧ LocallyComplete box pass A D := by
  refine ⟨fun c hc p hp => (hsound c hc).sound hSym p hp,?_⟩
  intro p hp hO
  obtain ⟨b,hb,hin⟩ := hlocal p hp hO
  exact henum b hb p hin

end PeriodicAcoustic.UniformAffineCover
