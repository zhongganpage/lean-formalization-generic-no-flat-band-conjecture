import Mathlib.Data.Rat.Encodable
import PeriodicAcoustic.FirstPassingCode
import PeriodicAcoustic.RationalIntervalUnionLength
import PeriodicAcoustic.RationalOpenIntervalCover

/-! Executable selection of nested finite rational interval unions using a
Boolean certificate verifier and exact rational retained-length tests. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace PeriodicAcoustic

/-- The represented open intervals. This open set has the measure of the
closed union, even when some of its endpoints meet. -/
def rationalOpenUnion (L : List (ℚ × ℚ)) : Set ℝ :=
  ⋃ p ∈ L, Ioo (p.1 : ℝ) (p.2 : ℝ)

private theorem rationalOpenUnion_isOpen (L : List (ℚ × ℚ)) : IsOpen (rationalOpenUnion L) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo

private theorem rationalOpenUnion_subset_closed (L : List (ℚ × ℚ)) :
    rationalOpenUnion L ⊆ rationalClosedUnion L.toFinset := by
  intro x hx
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨p,List.mem_toFinset.mpr hp,Ioo_subset_Icc_self hxp⟩

private theorem rationalOpenUnion_volume (L : List (ℚ × ℚ)) :
    volume (rationalOpenUnion L) = volume (rationalClosedUnion L.toFinset) := by
  apply measure_congr
  induction L with
  | nil => simp [rationalOpenUnion, rationalClosedUnion]
  | cons p L ih =>
    have ho : rationalOpenUnion (p::L) = Ioo (p.1 : ℝ) (p.2 : ℝ) ∪ rationalOpenUnion L := by
      ext x
      simp [rationalOpenUnion, List.mem_cons]
    have hc : rationalClosedUnion (p::L).toFinset =
        Icc (p.1 : ℝ) (p.2 : ℝ) ∪ rationalClosedUnion L.toFinset := by
      ext x
      simp [rationalClosedUnion]
    rw [ho,hc]
    exact (Ioo_ae_eq_Icc (μ := volume)).union ih

/-- This rational number is the exact retained fraction at stage n+1. -/
def rationalEtaRetainedFraction (n : ℕ) : ℚ := 1-(1/8)*(1/2)^n

theorem rationalEtaRetainedFraction_cast (n : ℕ) :
    ENNReal.ofReal (rationalEtaRetainedFraction n : ℝ) = etaRetainedFraction n := by
  simp [rationalEtaRetainedFraction, etaRetainedFraction]

theorem rationalEtaRetainedFraction_nonneg (n : ℕ) : 0 ≤ rationalEtaRetainedFraction n := by
  have hp : (1/2 : ℚ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  dsimp [rationalEtaRetainedFraction]
  linarith

/-- A distinct pair of certified intervals passes this Boolean separation
test only if it has a strict gap. Repeated codes for the same interval are
allowed and the interval is counted only once. -/
private def rationalUnionDisjointCheck (L : List (ℚ × ℚ)) : Bool :=
  L.all fun p => L.all fun r => decide (p = r ∨ p.2 < r.1 ∨ r.2 < p.1)

private theorem rationalUnionDisjointCheck_iff (L : List (ℚ × ℚ)) :
    rationalUnionDisjointCheck L = true ↔
      ∀ p ∈ L, ∀ r ∈ L, p = r ∨ p.2 < r.1 ∨ r.2 < p.1 := by
  simp only [rationalUnionDisjointCheck, List.all_eq_true, decide_eq_true_eq]

/-- Check every interval and finite certificate code, the exact retained
length, and disjointness of distinct selected intervals. -/
def rationalUnionStageCheck (test : ℕ → ℚ × ℚ → ℕ → Bool) (n : ℕ)
    (parent : List (ℚ × ℚ)) (candidate : List ((ℚ × ℚ) × ℕ)) : Bool :=
  let intervals := candidate.map Prod.fst
  rationalClosedUnionRetains (rationalEtaRetainedFraction n) parent.toFinset intervals.toFinset &&
    rationalUnionDisjointCheck intervals &&
    candidate.all fun p =>
      decide (p.1.1 < p.1.2) && RationalOpenIntervalCover.check parent p.1.1 p.1.2 && test n p.1 p.2

theorem rationalUnionStageCheck_iff (test : ℕ → ℚ × ℚ → ℕ → Bool) (n : ℕ)
    (parent : List (ℚ × ℚ)) (candidate : List ((ℚ × ℚ) × ℕ)) :
    let intervals := candidate.map Prod.fst
    rationalUnionStageCheck test n parent candidate = true ↔
      (etaRetainedFraction n * volume (rationalClosedUnion parent.toFinset) ≤
        volume (rationalClosedUnion intervals.toFinset)) ∧
      (∀ p ∈ intervals, ∀ r ∈ intervals, p = r ∨ p.2 < r.1 ∨ r.2 < p.1) ∧
      (∀ p ∈ candidate, p.1.1 < p.1.2 ∧
        Icc (p.1.1 : ℝ) (p.1.2 : ℝ) ⊆ rationalOpenUnion parent ∧ test n p.1 p.2 = true) := by
  dsimp only
  rw [rationalUnionStageCheck, Bool.and_eq_true, Bool.and_eq_true,
    rationalClosedUnionRetains_iff (rationalEtaRetainedFraction_nonneg n), rationalEtaRetainedFraction_cast,
    rationalUnionDisjointCheck_iff, List.all_eq_true, and_assoc]
  apply and_congr_right'
  apply and_congr_right'
  apply forall₂_congr
  intro p _
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, RationalOpenIntervalCover.check_iff]
  simp only [rationalOpenUnion, subset_def, mem_iUnion₂, mem_Ioo, exists_prop]
  exact ⟨fun h => ⟨h.1.1,h.1.2.2,h.2⟩,fun h => ⟨⟨h.1,h.1.le,h.2.1⟩,h.2.2⟩⟩

/-- A passing successor list exists at every stage whose parent is contained
in the initial union. The completeness proof is erased from execution. -/
def RationalUnionSearchComplete (test : ℕ → ℚ × ℚ → ℕ → Bool) (initial : List (ℚ × ℚ)) : Prop :=
  ∀ n parent, rationalClosedUnion parent.toFinset ⊆ rationalClosedUnion initial.toFinset →
    ∃ candidate, rationalUnionStageCheck test n parent candidate = true

/-- A rational closed interval suffices for a finite certificate whenever its
endpoints are nondegenerate and it lies in the certified region. -/
def RationalUnionCertificateComplete (test : ℕ → ℚ × ℚ → ℕ → Bool)
    (initial : List (ℚ × ℚ)) (U : ℕ → Set ℝ) : Prop :=
  ∀ n (p : ℚ × ℚ), p.1 < p.2 →
    Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ rationalClosedUnion initial.toFinset ∩ U n →
    ∃ code, test n p code = true

/-- The finite certificate test is sound relative to the initial union. -/
def RationalUnionCertificateSound (test : ℕ → ℚ × ℚ → ℕ → Bool)
    (initial : List (ℚ × ℚ)) (U : ℕ → Set ℝ) : Prop :=
  ∀ n (p : ℚ × ℚ) code, p.1 < p.2 → Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ rationalClosedUnion initial.toFinset →
    test n p code = true → Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ U n

private theorem rational_intervals_gap_of_disjoint {p r : ℚ × ℚ} (hp : p.1 < p.2) (hr : r.1 < r.2)
    (hd : Disjoint (Icc (p.1 : ℝ) (p.2 : ℝ)) (Icc (r.1 : ℝ) (r.2 : ℝ))) :
    p.2 < r.1 ∨ r.2 < p.1 := by
  by_contra h
  push Not at h
  have hx : max p.1 r.1 ≤ min p.2 r.2 :=
    le_min (max_le hp.le h.1) (max_le h.2 hr.le)
  have hxp : (p.1 : ℝ) ≤ (max p.1 r.1 : ℚ) ∧ ((max p.1 r.1 : ℚ) : ℝ) ≤ (p.2 : ℝ) :=
    ⟨by exact_mod_cast le_max_left p.1 r.1,by exact_mod_cast hx.trans (min_le_left p.2 r.2)⟩
  have hxr : (r.1 : ℝ) ≤ (max p.1 r.1 : ℚ) ∧ ((max p.1 r.1 : ℚ) : ℝ) ≤ (r.2 : ℝ) :=
    ⟨by exact_mod_cast le_max_right p.1 r.1,by exact_mod_cast hx.trans (min_le_right p.2 r.2)⟩
  exact (disjoint_left.mp hd) (show ((max p.1 r.1 : ℚ) : ℝ) ∈ Icc (p.1 : ℝ) (p.2 : ℝ) from hxp) hxr

/-- Positive measure of each open certified region relative to a parent
follows from fullness relative to the initial union. Inner approximation
by rational intervals therefore gives a candidate on which the tests pass. -/
theorem rationalUnionSearchComplete_of_open_full (test : ℕ → ℚ × ℚ → ℕ → Bool)
    (initial : List (ℚ × ℚ)) (U : ℕ → Set ℝ) (hU : ∀ n, IsOpen (U n))
    (hfull : ∀ n, volume (rationalClosedUnion initial.toFinset \ U n) = 0)
    (hc : RationalUnionCertificateComplete test initial U) : RationalUnionSearchComplete test initial := by
  classical
  intro n parent hparent
  let K := rationalClosedUnion parent.toFinset
  let V := rationalOpenUnion parent ∩ U n
  have hVJ : V ⊆ rationalClosedUnion initial.toFinset ∩ U n :=
    inter_subset_inter ((rationalOpenUnion_subset_closed parent).trans hparent) Subset.rfl
  by_cases hK : volume K = 0
  · refine ⟨[],(rationalUnionStageCheck_iff test n parent []).mpr ?_⟩
    simp [← show volume K = volume (rationalClosedUnion parent.toFinset) from rfl,hK]
  have hnull : volume (rationalOpenUnion parent \ U n) = 0 :=
    measure_mono_null (sdiff_subset_sdiff ((rationalOpenUnion_subset_closed parent).trans hparent) Subset.rfl) (hfull n)
  have hv : volume V = volume K := by
    have he : rationalOpenUnion parent \ (rationalOpenUnion parent \ U n) = V := by ext x; simp [V]
    rw [← he,measure_sdiff_null hnull,rationalOpenUnion_volume]
  have hfin : volume K ≠ ∞ := (rationalClosedUnion_isCompact parent.toFinset).measure_lt_top.ne
  have hm : etaRetainedFraction n * volume K < volume V := by
    rw [hv]
    simpa only [one_mul] using ENNReal.mul_lt_mul_left hK hfin (etaRetainedFraction_lt_one n)
  obtain ⟨F,hF,hmF⟩ := exists_rationalClosedUnion_subset_measure_gt
    ((rationalOpenUnion_isOpen parent).inter (hU n)) hm
  obtain ⟨G,hG,hdisj,hGF⟩ := exists_disjoint_rationalClosedUnion F (fun p hp => (hF p hp).1)
  have hGV (p : ℚ × ℚ) (hp : p ∈ G) : Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ V := by
    intro x hx
    have hxG : x ∈ rationalClosedUnion G := mem_iUnion₂.mpr ⟨p,hp,hx⟩
    rw [hGF] at hxG
    obtain ⟨r,hr,hxr⟩ := mem_iUnion₂.mp hxG
    exact (hF r hr).2 hxr
  have hcode (p : ℚ × ℚ) (hp : p ∈ G) : ∃ code, test n p code = true :=
    hc n p (hG p hp) ((hGV p hp).trans hVJ)
  let candidate : List ((ℚ × ℚ) × ℕ) := G.toList.attach.map fun p =>
    (p.val,Classical.choose (hcode p.val (Finset.mem_toList.mp p.property)))
  have hI : candidate.map Prod.fst = G.toList := by
    rw [List.map_map]
    exact List.attach_map_subtype_val G.toList
  refine ⟨candidate,(rationalUnionStageCheck_iff test n parent candidate).mpr ⟨?_,?_,?_⟩⟩
  · rw [hI,Finset.toList_toFinset,hGF]
    exact hmF.le
  · rw [hI]
    intro p hp r hr
    have hpG := Finset.mem_toList.mp hp
    have hrG := Finset.mem_toList.mp hr
    by_cases hpr : p = r
    · exact Or.inl hpr
    · exact Or.inr (rational_intervals_gap_of_disjoint (hG p hpG) (hG r hrG) (hdisj p hpG r hrG hpr))
  · intro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    have hrG := Finset.mem_toList.mp r.property
    exact ⟨hG r.val hrG,(hGV r.val hrG).trans inter_subset_left,Classical.choose_spec (hcode r.val hrG)⟩

/-- A passing candidate lies in the interior of the preceding closed union. -/
theorem rationalUnionStage_subset_interior (test : ℕ → ℚ × ℚ → ℕ → Bool) (n : ℕ)
    (parent : List (ℚ × ℚ)) (candidate : List ((ℚ × ℚ) × ℕ))
    (h : rationalUnionStageCheck test n parent candidate = true) :
    rationalClosedUnion (candidate.map Prod.fst).toFinset ⊆ interior (rationalClosedUnion parent.toFinset) := by
  have hc := ((rationalUnionStageCheck_iff test n parent candidate).mp h).2.2
  have ho : rationalOpenUnion parent ⊆ interior (rationalClosedUnion parent.toFinset) :=
    interior_maximal (rationalOpenUnion_subset_closed parent) (rationalOpenUnion_isOpen parent)
  intro x hx
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact ho ((hc q hq).2.1 hxp)

private def rationalUnionCandidate (m : ℕ) : List ((ℚ × ℚ) × ℕ) :=
  (Encodable.decode (α := List ((ℚ × ℚ) × ℕ)) m).getD []

private theorem exists_accepted_union_code (test : ℕ → ℚ × ℚ → ℕ → Bool) (n : ℕ)
    (parent : List (ℚ × ℚ)) (h : ∃ candidate, rationalUnionStageCheck test n parent candidate = true) :
    ∃ m, rationalUnionStageCheck test n parent (rationalUnionCandidate m) = true := by
  obtain ⟨candidate,hc⟩ := h
  refine ⟨Encodable.encode candidate,?_⟩
  simpa [rationalUnionCandidate] using hc

/-- Choose the first finite list of rational intervals and certificate codes
that passes the stage checks. Search prefixes double before each bounded scan.
The existence proof has no runtime role. -/
def firstAcceptedRationalUnion (test : ℕ → ℚ × ℚ → ℕ → Bool) (n : ℕ)
    (parent : List (ℚ × ℚ)) (h : ∃ candidate, rationalUnionStageCheck test n parent candidate = true) :
    {candidate // rationalUnionStageCheck test n parent candidate = true} := by
  let m := firstPassingCode (fun code => rationalUnionStageCheck test n parent (rationalUnionCandidate code))
    (exists_accepted_union_code test n parent h)
  exact ⟨rationalUnionCandidate m.val,m.property⟩

attribute [irreducible] firstAcceptedRationalUnion

/-- The computable list of endpoints selected at each finite stage. -/
def nestedRationalUnion (test : ℕ → ℚ × ℚ → ℕ → Bool) (initial : List (ℚ × ℚ))
    (hcomplete : RationalUnionSearchComplete test initial) (n : ℕ) :
    {L : List (ℚ × ℚ) // rationalClosedUnion L.toFinset ⊆ rationalClosedUnion initial.toFinset} :=
  Nat.rec ⟨initial,Subset.rfl⟩ (fun j parent =>
    let child := firstAcceptedRationalUnion test j parent.val (hcomplete j parent.val parent.property)
    ⟨child.val.map Prod.fst,((rationalUnionStage_subset_interior test j parent.val child.val child.property).trans
      interior_subset).trans parent.property⟩) n

/-- The selected successor is exactly the interval list of a passing encoded
candidate, including its finite certificate codes. -/
theorem nestedRationalUnion_stage (test : ℕ → ℚ × ℚ → ℕ → Bool) (initial : List (ℚ × ℚ))
    (hcomplete : RationalUnionSearchComplete test initial) (n : ℕ) :
    let parent := (nestedRationalUnion test initial hcomplete n).val
    let successor := (nestedRationalUnion test initial hcomplete (n+1)).val
    ∃ candidate : List ((ℚ × ℚ) × ℕ), successor = candidate.map Prod.fst ∧
      rationalUnionStageCheck test n parent candidate = true := by
  let parent := nestedRationalUnion test initial hcomplete n
  let child := firstAcceptedRationalUnion test n parent.val (hcomplete n parent.val parent.property)
  exact ⟨child.val,rfl,child.property⟩

/-- The intersection of the executable sequence is closed, lies in every
certified region, and retains at least three quarters of the initial measure. -/
theorem nestedRationalUnion_closed_positive_measure
    (test : ℕ → ℚ × ℚ → ℕ → Bool) (initial : List (ℚ × ℚ))
    (hcomplete : RationalUnionSearchComplete test initial)
    (hpositive : 0 < volume (rationalClosedUnion initial.toFinset))
    (U : ℕ → Set ℝ) (hsound : RationalUnionCertificateSound test initial U) :
    let K (n : ℕ) := rationalClosedUnion (nestedRationalUnion test initial hcomplete n).val.toFinset
    IsClosed (⋂ n, K n) ∧ (⋂ n, K n) ⊆ (rationalClosedUnion initial.toFinset ∩ ⋂ n, U n) ∧
      ENNReal.ofReal (3/4) * volume (rationalClosedUnion initial.toFinset) ≤ volume (⋂ n, K n) ∧
      0 < volume (⋂ n, K n) := by
  dsimp only
  let J := rationalClosedUnion initial.toFinset
  let L (n : ℕ) := (nestedRationalUnion test initial hcomplete n).val
  let K (n : ℕ) := rationalClosedUnion (L n).toFinset
  have hinit : K 0 = J := rfl
  have hstep (n : ℕ) : K (n+1) ⊆ interior (K n) ∩ U n ∧
      etaRetainedFraction n * volume (K n) ≤ volume (K (n+1)) := by
    obtain ⟨candidate,heq,hpass⟩ := nestedRationalUnion_stage test initial hcomplete n
    change L (n+1) = candidate.map Prod.fst at heq
    change rationalUnionStageCheck test n (L n) candidate = true at hpass
    have hnest := rationalUnionStage_subset_interior test n (L n) candidate hpass
    have hc := (rationalUnionStageCheck_iff test n (L n) candidate).mp hpass
    dsimp only [K]
    rw [heq]
    refine ⟨?_,hc.1⟩
    intro x hx
    obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨hpos,hcover,hcode⟩ := hc.2.2 q hq
    have hsub : rationalClosedUnion (L n).toFinset ⊆ J := (nestedRationalUnion test initial hcomplete n).property
    have hqJ := hcover.trans ((rationalOpenUnion_subset_closed (L n)).trans hsub)
    exact ⟨hnest hx,hsound n q.1 q.2 hpos hqJ hcode hxp⟩
  have hanti : Antitone K := antitone_nat_of_succ_le fun n =>
    (hstep n).1.trans (inter_subset_left.trans interior_subset)
  have hbound : ∀ n, (∏ i ∈ Finset.range n, etaRetainedFraction i) * volume J ≤ volume (K n) := by
    intro n
    induction n with
    | zero => simp [hinit]
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_comm _ (etaRetainedFraction n), mul_assoc]
      exact (mul_le_mul_right ih (etaRetainedFraction n)).trans (hstep n).2
  have hclosed (n : ℕ) : IsClosed (K n) := (rationalClosedUnion_isCompact (L n).toFinset).isClosed
  have hvol : ENNReal.ofReal (3/4) * volume J ≤ volume (⋂ n, K n) := by
    have hfin : volume (K 0) ≠ ∞ := (rationalClosedUnion_isCompact (L 0).toFinset).measure_lt_top.ne
    rw [hanti.measure_iInter (fun n => (hclosed n).measurableSet.nullMeasurableSet) ⟨0,hfin⟩]
    exact le_iInf fun n => (mul_le_mul_left (etaRetainedFraction_partial_product n) (volume J)).trans (hbound n)
  have hthree : 0 < ENNReal.ofReal (3/4) := ENNReal.ofReal_pos.mpr (by norm_num)
  refine ⟨isClosed_iInter hclosed,?_,hvol,(ENNReal.mul_pos hthree.ne' hpositive.ne').trans_le hvol⟩
  intro x hx
  have hxK := mem_iInter.mp hx
  have hxJ : x ∈ J := hinit ▸ hxK 0
  exact ⟨hxJ,mem_iInter.mpr fun n => (hstep n).1 (hxK (n+1)) |>.2⟩

end PeriodicAcoustic
