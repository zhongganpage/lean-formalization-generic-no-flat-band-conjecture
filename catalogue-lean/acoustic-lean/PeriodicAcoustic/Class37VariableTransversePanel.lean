import PeriodicAcoustic.Class35TransverseFibre
import PeriodicAcoustic.Class35Crossing
import PeriodicAcoustic.Class37CompactEnergyMeasure
import PeriodicAcoustic.Class37CentralPhaseSelection
import PeriodicAcoustic.Class37PotentialIncidence
import PeriodicAcoustic.PhasePeriodicity

/-! Phase periodicity and closed joint incidence for a variable positive
transverse coefficient, and simultaneous phase selection from a uniform
thin-band measure hypothesis. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace PeriodicAcoustic.Class37

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem continuous_linkedPhase_padding : Continuous fun b : TransversePhase => linkedPhase b 0 0 := by
  apply continuous_pi
  refine Fin.cases continuous_const (fun j => ?_)
  change Continuous fun b : TransversePhase => b j - (0 : TransversePhase) j * 0
  exact (continuous_apply j).sub continuous_const

private theorem exists_variableTransverse_padded_below
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hSym : ∀ y i j, G y i j = G y j i)
    (hPos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j)) (R : ℝ) :
    ∃ (A : Field) (γ : ℝ), BoundedField A ∧ 0 < γ ∧ RealElliptic A γ ∧
      ∀ b : TransversePhase, ∀ E < R, Present A (linkedPhase b 0 0) E ↔ TransverseWeakPresent G b E := by
  let p := (2*Real.pi)^2
  let a := (|R|+1)/p
  have hp : 0 < p := by dsimp [p]; positivity
  have ha : 0 < a := div_pos (by positivity) hp
  let A := stationaryField (fun _ => a) G 0
  have hA : ∀ i j, Continuous (fun x => A x i j) :=
    stationaryField_continuous (fun _ => a) G 0 continuous_const hG
  obtain ⟨γ,hγ,hEll⟩ := (positiveField_iff_uniform hA).mp
    (stationaryField_positive (fun _ => a) G 0 (fun _ => ha) hPos)
  have hG₀ (y : TransverseCell) (z : TransversePhase) : 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j) := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hPos y z hz).le
  have hR : R < a*(2*Real.pi)^2 := by
    change R < (|R|+1)/p*p
    rw [div_mul_cancel₀ _ hp.ne']
    linarith only [le_abs_self R]
  refine ⟨A,γ,continuous_boundedField hA,hγ,hEll,fun b E hE => ?_⟩
  exact (stationaryField_present_iff_transverse_below (fun _ => a) G b 0
    continuous_const (fun _ => ha.le) hG hSym hG₀
    (axialSliceThreshold_ge continuous_const ha.le (fun _ => le_rfl)) (hE.trans hR)).trans
      (transversePresent_iff_transverseWeakPresent G hG b E)

/-- Reciprocal lattice translation of the phase preserves every weak
transverse eigenvalue for a variable material tensor. -/
theorem transverseWeakPresent_add_latticeShift_iff
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hSym : ∀ y i j, G y i j = G y j i)
    (hPos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (b : TransversePhase) (r : TransverseIndex) (E : ℝ) :
    TransverseWeakPresent G (b+transverseLatticeShift (2*Real.pi) r) E ↔ TransverseWeakPresent G b E := by
  have hE : E < E+1 := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨A,_,_,_,_,hpad⟩ := exists_variableTransverse_padded_below G hG hSym hPos (E+1)
  let q : Phase := fun i => linkedPhase b 0 0 i / (2*Real.pi)
  have hp : 2*Real.pi ≠ 0 := by positivity
  have heq : physicalPhase q = linkedPhase b 0 0 := by
    funext i
    exact mul_div_cancel₀ _ hp
  have hshift : physicalPhase (fun i => q i+(padTransverseFrequency r i : ℝ)) =
      linkedPhase (b+transverseLatticeShift (2*Real.pi) r) 0 0 := by
    funext i
    have hi : physicalPhase (fun i => q i+(padTransverseFrequency r i : ℝ)) i =
        linkedPhase b 0 0 i+(2*Real.pi)*(padTransverseFrequency r i : ℝ) := by
      simp only [physicalPhase,mul_add]
      rw [← heq]
      rfl
    rw [hi]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [linkedPhase,padTransverseFrequency]
    · simp [linkedPhase,padTransverseFrequency,transverseLatticeShift,Pi.add_apply]
  rw [← hpad _ E hE, ← hpad b E hE, ← hshift, ← heq]
  exact present_physicalPhase_add_integer_iff A q (padTransverseFrequency r) E

/-- Joint phase-energy incidence is closed for the actual variable
two-dimensional weak fibre. Any local energy neighborhood fits under
the first unwanted axial mode of a sufficiently stiff padding. -/
theorem isClosed_transverseWeakPresent
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hSym : ∀ y i j, G y i j = G y j i)
    (hPos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j)) :
    IsClosed {p : TransversePhase × ℝ | TransverseWeakPresent G p.1 p.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  have hR : p.2 < p.2+1 := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨A,γ,hA,hγ,hEll,hpad⟩ := exists_variableTransverse_padded_below G hG hSym hPos (p.2+1)
  let P := {q : TransversePhase × ℝ | Present A (linkedPhase q.1 0 0) q.2}
  have hP : IsClosed P := by
    simpa only [P,PresentWithPotential,zero_apply,inner_zero_right,add_zero,Present] using
      isClosed_presentWithPotential_along A hA hγ hEll 0 _ continuous_linkedPhase_padding
  have hnot : p ∈ Pᶜ := fun h => hp ((hpad p.1 p.2 hR).mp h)
  have hnear : {q : TransversePhase × ℝ | q.2 < p.2+1} ∈ 𝓝 p :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds hR
  refine Filter.mem_of_superset (inter_mem hnear (hP.isOpen_compl.mem_nhds hnot)) ?_
  rintro q ⟨hq,hout⟩ h
  exact hout ((hpad q.1 q.2 hq).mpr h)

/-- Global phase set where the variable transverse weak spectrum meets
the closed energy band. -/
def transverseWeakBadSet (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (e g : ℝ) : Set TransversePhase :=
  {b | ∃ E ∈ Icc (e-g) (e+g), TransverseWeakPresent G b E}

theorem transverseWeakBadPhases_measurable
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hSym : ∀ y i j, G y i j = G y j i)
    (hPos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j)) (e g : ℝ) :
    MeasurableSet (transversePhaseBox (2*Real.pi) ∩ transverseWeakBadSet G e g) := by
  let S := {q : TransversePhase × ℝ | TransverseWeakPresent G q.1 q.2}
  let B := Icc (0 : TransversePhase) (fun _ => 2*Real.pi)
  have hcompact : IsCompact (bandIncidence S B e g) :=
    bandIncidence_isCompact (isClosed_transverseWeakPresent G hG hSym hPos) isCompact_Icc e g
  have heq : transversePhaseBox (2*Real.pi) ∩ transverseWeakBadSet G e g =
      transversePhaseBox (2*Real.pi) ∩ bandIncidence S B e g := by
    ext b
    constructor
    · rintro ⟨hb,E,hE,hp⟩
      exact ⟨hb,⟨fun i => (hb i).1.le,fun i => (hb i).2⟩,E,hE,hp⟩
    · rintro ⟨hb,_,E,hE,hp⟩
      exact ⟨hb,E,hE,hp⟩
  rw [heq]
  exact (transversePhaseBox_measurable _).inter hcompact.isClosed.measurableSet

/-- The source thin-band premise, in unnormalized Lebesgue area on one
phase cell. The tolerance can be chosen uniformly over all energies. -/
def UniformTransverseThinBand (G : TransverseCell → Fin 2 → Fin 2 → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ e,
    volume {b ∈ transversePhaseBox (2*Real.pi) |
      ∃ E : ℝ, |E-e| < δ ∧ TransverseWeakPresent G b E} < ε

/-- Uniformly small thin-band area gives one real phase avoiding every
member of any finite collection of translated closed bands. -/
theorem exists_uniform_transverseWeak_phase_avoidance {ι : Type*} [Fintype ι]
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hSym : ∀ y i j, G y i j = G y j i)
    (hPos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hsmall : UniformTransverseThinBand G) :
    ∃ g > 0, ∀ (offset : ι → TransversePhase) (center : ι → ℝ),
      ∃ b ∈ transversePhaseBox (2*Real.pi), ∀ i, ∀ E ∈ Icc (center i-g) (center i+g),
        ¬ TransverseWeakPresent G (b+offset i) E := by
  have hper (e g : ℝ) (b : TransversePhase) (r : TransverseIndex) (hb : b ∈ transverseWeakBadSet G e g) :
      b+transverseLatticeShift (2*Real.pi) r ∈ transverseWeakBadSet G e g := by
    obtain ⟨E,hE,h⟩ := hb
    exact ⟨E,hE,(transverseWeakPresent_add_latticeShift_iff G hG hSym hPos b r E).mpr h⟩
  have hclosedArea (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ g : ℝ, 0 < g ∧ ∀ e,
      volume (transversePhaseBox (2*Real.pi) ∩ transverseWeakBadSet G e g) < ε := by
    obtain ⟨δ,hδ,harea⟩ := hsmall ε hε
    refine ⟨δ/2,by positivity,fun e => ?_⟩
    refine (measure_mono (s := transversePhaseBox (2*Real.pi) ∩ transverseWeakBadSet G e (δ/2))
      (fun b hb => ?_)).trans_lt (harea e)
    obtain ⟨hbox,E,hE,h⟩ := hb
    exact ⟨hbox,E,abs_lt.mpr ⟨by linarith only [hE.1,hδ],by linarith only [hE.2,hδ]⟩,h⟩
  obtain ⟨g,hg,h⟩ := exists_uniform_translated_phase_avoidance (ι := ι) (p := 2*Real.pi) (by positivity)
    (transverseWeakBadSet G) (transverseWeakBadPhases_measurable G hG hSym hPos) hper hclosedArea
  refine ⟨g,hg,fun offset center => ?_⟩
  obtain ⟨b,hb,havoid⟩ := h offset center
  exact ⟨b,hb,fun i E hE hP => havoid i ⟨E,hE,hP⟩⟩

/-- In particular, the same radius works uniformly on all linked phases
of a finite central axial band. -/
theorem exists_uniform_transverseWeak_axial_panel (N : ℕ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hSym : ∀ y i j, G y i j = G y j i)
    (hPos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hsmall : UniformTransverseThinBand G) :
    ∃ g > 0, ∀ (c : TransversePhase) (e : ℝ),
      ∃ b ∈ transversePhaseBox (2*Real.pi), ∀ (n : ℤ), -(N : ℤ) ≤ n → n ≤ N →
        ∀ E ∈ Icc (e-g) (e+g), ¬ TransverseWeakPresent G (b+((2*Real.pi*(n : ℝ)) • c)) E := by
  let J := Finset.Icc (-(N : ℤ)) (N : ℤ)
  obtain ⟨g,hg,hu⟩ := exists_uniform_transverseWeak_phase_avoidance (ι := J) G hG hSym hPos hsmall
  refine ⟨g,hg,fun c e => ?_⟩
  obtain ⟨b,hb,h⟩ := hu (fun j => (2*Real.pi*(j.1 : ℝ)) • c) (fun _ => e)
  exact ⟨b,hb,fun n hn₀ hn₁ E hE => h ⟨n,Finset.mem_Icc.mpr ⟨hn₀,hn₁⟩⟩ E hE⟩

end PeriodicAcoustic.Class37
