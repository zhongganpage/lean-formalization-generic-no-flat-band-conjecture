import PeriodicAcoustic.EtaSchurWindowPanel
import PeriodicAcoustic.EtaSchurRectangleSoundness
import PeriodicAcoustic.EtaTranscendentalUnionSearch

/-! Both effective constructions of Class 116 using the exact finite
rectangle certificate test. Only the all-energy Class 49 anchor is an
external spectral hypothesis. -/

open Set MeasureTheory
open scoped ENNReal

namespace PeriodicAcoustic.Inertia.R159

theorem etaField_nonflat_iff_exact_schur_rectangle (η e : ℝ) :
    (|η| < 1 ∧ ¬ Flat (etaField η) (fourierEnergyUnit*e)) ↔
      ∃ c : EtaSchurRectangleData, c.check = true ∧ (η,e) ∈ c.box.interior := by
  constructor
  · rintro ⟨hη,hmiss⟩
    exact etaSchurRectangle_locallyComplete η e hη hmiss
  · rintro ⟨c,hc,hmem⟩
    exact (etaField_nonflat_iff_exists_rectangle η e).mpr ⟨c.box,c.valid_of_check hc,hmem⟩

/-- A compact set of admissible nonflat pairs has a finite cover by
interiors of rectangles accepted by the exact finite checker. -/
theorem etaField_nonflatOn_compact_iff_exact_rectangle_cover {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    (∀ p ∈ K, |p.1| < 1 ∧ ¬ Flat (etaField p.1) (fourierEnergyUnit*p.2)) ↔
      ∃ T : Finset {c : EtaSchurRectangleData // c.check = true},
        K ⊆ ⋃ c ∈ T, c.val.box.interior := by
  constructor
  · intro h
    apply hK.elim_finite_subcover (fun c : {c : EtaSchurRectangleData // c.check = true} =>
      c.val.box.interior) (fun c => c.val.box.isOpen_interior)
    intro p hp
    obtain ⟨c,hc,hmem⟩ := (etaField_nonflat_iff_exact_schur_rectangle p.1 p.2).mp (h p hp)
    exact mem_iUnion.mpr ⟨⟨c,hc⟩,hmem⟩
  · rintro ⟨T,hT⟩ p hp
    obtain ⟨c,_,hmem⟩ := mem_iUnion₂.mp (hT hp)
    exact (etaField_nonflat_iff_exact_schur_rectangle p.1 p.2).mpr ⟨c.val,c.property,hmem⟩

theorem etaSchurSingletonSearchComplete (hanchor : NoFlatOn Class49.tensor.field univ)
    {l r : ℚ} (hl : -1 < l) (hr : r < 1) :
    RationalIntervalSearchComplete (etaStageTest etaSchurWindowCode) (l,r) :=
  etaStageTest_complete_of_local_spectral_brackets hanchor etaSchurWindowCode (l,r) hl hr
    (fun n _ hη a b hab => exists_etaSchurWindowCode_of_local etaSchurRectangle_locallyComplete n hη a b hab)

/-- An executable midpoint at any requested stage. Termination follows
from the Class 49 anchor via local completeness of the finite checker. -/
def etaSchurAmplitudeApprox (hanchor : NoFlatOn Class49.tensor.field univ)
    {l r : ℚ} (hl : -1 < l) (hlr : l < r) (hr : r < 1) (n : ℕ) : ℚ :=
  nestedRationalMidpoint (etaStageTest etaSchurWindowCode) (l,r) hlr
    (etaSchurSingletonSearchComplete hanchor hl hr) n

/-- The explicit midpoint algorithm computes a transcendental amplitude
with no flat bands at any energy inside any admissible rational bracket. -/
theorem exists_eta_computed_by_schur_rectangles (hanchor : NoFlatOn Class49.tensor.field univ)
    {l r : ℚ} (hl : -1 < l) (hlr : l < r) (hr : r < 1) :
    ∃ η ∈ Icc (l : ℝ) (r : ℝ), Transcendental ℤ η ∧ NoFlatOn (etaField η) univ ∧
      ∀ n, |(etaSchurAmplitudeApprox hanchor hl hlr hr (n+1) : ℝ)-η| ≤ (1/2)^(n+1) :=
  exists_eta_computed_of_complete_stage_tests etaSchurWindowCode (l,r) hlr hl hr
    (etaSchurSingletonSearchComplete hanchor hl hr)
    (fun _ _ _ hc _ hη _ _ he =>
      (etaSchurWindowCode_sound EtaSchurRectangleData.valid_of_check hc hη he).2)

theorem etaSchurUnionCertificateComplete (initial : List (ℚ × ℚ)) :
    RationalUnionCertificateComplete etaSchurAmplitudeCoverCode initial etaStageGood := by
  intro n p hp hsub
  exact exists_etaSchurAmplitudeCoverCode_of_local etaSchurRectangle_locallyComplete n p hp.le
    (fun _ hη => (hsub hη).2)

theorem etaSchurUnionCertificateSound (initial : List (ℚ × ℚ)) :
    RationalUnionCertificateSound etaSchurAmplitudeCoverCode initial etaStageGood := by
  intro n p code _ _ hc η hη
  exact etaSchurAmplitudeCoverCode_sound EtaSchurRectangleData.valid_of_check hc hη

/-- The executable list of certified rational intervals at any requested
stage of the positive-measure construction. -/
def etaSchurUnionIntervals (hanchor : NoFlatOn Class49.tensor.field univ)
    {l r : ℚ} (hl : -1 < l) (hr : r < 1) (n : ℕ) : List (ℚ × ℚ) :=
  (nestedRationalUnion etaSchurAmplitudeCoverCode [(l,r)]
    (etaUnionSearchComplete_of_class49_anchor hanchor etaSchurAmplitudeCoverCode hl hr
      (etaSchurUnionCertificateComplete [(l,r)])) n).val

/-- The explicitly computed nested unions retain at least three quarters
of the initial measure, and their intersection consists entirely of
transcendental amplitudes good at every energy. -/
theorem etaSchurUnionIntervals_spec (hanchor : NoFlatOn Class49.tensor.field univ)
    {l r : ℚ} (hl : -1 < l) (hlr : l < r) (hr : r < 1) :
    let L := etaSchurUnionIntervals hanchor hl hr
    let K (n : ℕ) := rationalClosedUnion (L n).toFinset
    L 0 = [(l,r)] ∧ (∀ n, K (n+1) ⊆ interior (K n)) ∧ IsClosed (⋂ n, K n) ∧
      (∀ η ∈ (⋂ n, K n), η ∈ Icc (l : ℝ) (r : ℝ) ∧ Transcendental ℤ η ∧ NoFlatOn (etaField η) univ) ∧
      ENNReal.ofReal (3/4)*volume (Icc (l : ℝ) (r : ℝ)) ≤ volume (⋂ n, K n) ∧
      0 < volume (⋂ n, K n) :=
  eta_transcendental_noFlat_executable_union_of_class49_anchor hanchor etaSchurAmplitudeCoverCode hl hlr hr
    (etaSchurUnionCertificateComplete [(l,r)]) (etaSchurUnionCertificateSound [(l,r)])

end PeriodicAcoustic.Inertia.R159
