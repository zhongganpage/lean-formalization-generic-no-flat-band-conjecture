import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Tactic.Linarith
import PeriodicAcoustic.FirstPassingCode

/-! A computable search through rational closed intervals with a provable
success at every stage. The Boolean test may include real-fibre certificates
and polynomial root exclusion. -/

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

/-- A candidate has rational endpoints and a finite certificate code. Unused
codes give a degenerate interval, which never passes the stage test. -/
def rationalIntervalCandidate (m : ℕ) : (ℚ × ℚ) × ℕ :=
  (Encodable.decode (α := (ℚ × ℚ) × ℕ) m).getD ((0,0),0)

theorem rationalIntervalCandidate_surjective : Function.Surjective rationalIntervalCandidate := by
  intro I
  exact ⟨Encodable.encode I, by simp [rationalIntervalCandidate]⟩

/-- A certified child is strictly inside its parent, has positive length and
has length at most 2^(-n-1). -/
def RationalIntervalAccepts (test : ℕ → ℚ × ℚ → ℕ → Bool) (n : ℕ)
    (parent : ℚ × ℚ) (child : (ℚ × ℚ) × ℕ) : Prop :=
  parent.1 < child.1.1 ∧ child.1.1 < child.1.2 ∧ child.1.2 < parent.2 ∧
    child.1.2-child.1.1 ≤ (1/2)^(n+1) ∧ test n child.1 child.2 = true

instance (test : ℕ → ℚ × ℚ → ℕ → Bool) (n : ℕ) (parent : ℚ × ℚ) (child : (ℚ × ℚ) × ℕ) :
    Decidable (RationalIntervalAccepts test n parent child) := by
  unfold RationalIntervalAccepts
  infer_instance

/-- The tested parents at stage n lie in the supplied initial interval. -/
def RationalIntervalStage (test : ℕ → ℚ × ℚ → ℕ → Bool) (initial : ℚ × ℚ)
    (n : ℕ) (I : ℚ × ℚ) : Prop :=
  initial.1 ≤ I.1 ∧ I.2 ≤ initial.2 ∧ I.1 < I.2 ∧ (n = 0 ∨ ∃ code, test (n-1) I code = true)

/-- The search hypothesis says that the supplied Boolean tests have at least
one accepted rational child at every tested nondegenerate parent. -/
def RationalIntervalSearchComplete (test : ℕ → ℚ × ℚ → ℕ → Bool) (initial : ℚ × ℚ) : Prop :=
  ∀ n parent, RationalIntervalStage test initial n parent → ∃ child, RationalIntervalAccepts test n parent child

private theorem exists_accepted_code (test : ℕ → ℚ × ℚ → ℕ → Bool) (n : ℕ) (parent : ℚ × ℚ)
    (h : ∃ child, RationalIntervalAccepts test n parent child) :
    ∃ m, RationalIntervalAccepts test n parent (rationalIntervalCandidate m) := by
  obtain ⟨child,hc⟩ := h
  obtain ⟨m,rfl⟩ := rationalIntervalCandidate_surjective child
  exact ⟨m,hc⟩

/-- The fixed rule is to choose the first accepted code. The existence proof is
erased from the executable search. -/
def firstAcceptedRationalInterval (test : ℕ → ℚ × ℚ → ℕ → Bool) (n : ℕ) (parent : ℚ × ℚ)
    (h : ∃ child, RationalIntervalAccepts test n parent child) :
    {child // RationalIntervalAccepts test n parent child} := by
  let pass (code : ℕ) := decide (RationalIntervalAccepts test n parent (rationalIntervalCandidate code))
  have hex : ∃ code, pass code = true := by
    obtain ⟨code,hcode⟩ := exists_accepted_code test n parent h
    exact ⟨code,decide_eq_true hcode⟩
  let code := firstPassingCode pass hex
  refine ⟨rationalIntervalCandidate code.val,?_⟩
  exact of_decide_eq_true code.property

attribute [irreducible] firstAcceptedRationalInterval

private theorem rationalIntervalStage_next {test : ℕ → ℚ × ℚ → ℕ → Bool}
    {initial parent : ℚ × ℚ} {child : (ℚ × ℚ) × ℕ} {n : ℕ}
    (hparent : RationalIntervalStage test initial n parent)
    (hchild : RationalIntervalAccepts test n parent child) :
    RationalIntervalStage test initial (n+1) child.1 := by
  refine ⟨hparent.1.trans hchild.1.le,hchild.2.2.1.le.trans hparent.2.1,hchild.2.1,Or.inr ⟨child.2,?_⟩⟩
  rw [Nat.add_sub_cancel]
  exact hchild.2.2.2.2

/-- The computable sequence of accepted intervals. -/
def nestedRationalInterval (test : ℕ → ℚ × ℚ → ℕ → Bool) (initial : ℚ × ℚ)
    (hinit : initial.1 < initial.2) (hcomplete : RationalIntervalSearchComplete test initial)
    (n : ℕ) : {I // RationalIntervalStage test initial n I} :=
  Nat.rec (motive := fun j => {I // RationalIntervalStage test initial j I})
    ⟨initial,le_rfl,le_rfl,hinit,Or.inl rfl⟩
    (fun j parent =>
      let child := firstAcceptedRationalInterval test j parent.val (hcomplete j parent.val parent.property)
      ⟨child.val.1,rationalIntervalStage_next parent.property child.property⟩) n

set_option maxHeartbeats 3000000 in
theorem nestedRationalInterval_accepts (test : ℕ → ℚ × ℚ → ℕ → Bool) (initial : ℚ × ℚ)
    (hinit : initial.1 < initial.2) (hcomplete : RationalIntervalSearchComplete test initial) (n : ℕ) :
    let parent := (nestedRationalInterval test initial hinit hcomplete n).val
    let child := (nestedRationalInterval test initial hinit hcomplete (n+1)).val
    parent.1 < child.1 ∧ child.1 < child.2 ∧ child.2 < parent.2 ∧
      child.2-child.1 ≤ (1/2)^(n+1) ∧ ∃ code : ℕ, test n child code = true := by
  dsimp only
  let parent := nestedRationalInterval test initial hinit hcomplete n
  let child := firstAcceptedRationalInterval test n parent.val (hcomplete n parent.val parent.property)
  have hprojection : (nestedRationalInterval test initial hinit hcomplete (n+1)).val = child.val.1 := rfl
  rw [hprojection]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := child.property
  exact ⟨h₁,h₂,h₃,h₄,child.val.2,h₅⟩

/-- The rational midpoint is an executable approximation to the selected
amplitude. -/
def nestedRationalMidpoint (test : ℕ → ℚ × ℚ → ℕ → Bool) (initial : ℚ × ℚ)
    (hinit : initial.1 < initial.2) (hcomplete : RationalIntervalSearchComplete test initial) (n : ℕ) : ℚ :=
  let I := (nestedRationalInterval test initial hinit hcomplete n).val
  (I.1+I.2)/2

set_option maxHeartbeats 1000000 in
/-- The certified closed intervals have exactly one common point. Rational
midpoints approximate it with the stated prescribed accuracy, and those
midpoints converge to the point. -/
theorem nestedRationalInterval_existsUnique_limit (test : ℕ → ℚ × ℚ → ℕ → Bool) (initial : ℚ × ℚ)
    (hinit : initial.1 < initial.2) (hcomplete : RationalIntervalSearchComplete test initial) :
    let I (n : ℕ) := (nestedRationalInterval test initial hinit hcomplete n).val
    ∃! x : ℝ, (∀ n, x ∈ Icc ((I n).1 : ℝ) ((I n).2 : ℝ)) ∧
      (∀ n, |(nestedRationalMidpoint test initial hinit hcomplete (n+1) : ℝ)-x| ≤ (1/2)^(n+1)) ∧
      Tendsto (fun n => (nestedRationalMidpoint test initial hinit hcomplete (n+1) : ℝ)) atTop (𝓝 x) := by
  dsimp only
  let I (n : ℕ) := (nestedRationalInterval test initial hinit hcomplete n).val
  let K (n : ℕ) := Icc ((I n).1 : ℝ) ((I n).2 : ℝ)
  have hlen (n : ℕ) : ((I (n+1)).2 : ℝ)-((I (n+1)).1 : ℝ) ≤ (1/2)^(n+1) := by
    have h := nestedRationalInterval_accepts test initial hinit hcomplete n
    have hq : (I (n+1)).2-(I (n+1)).1 ≤ (1/2 : ℚ)^(n+1) := h.2.2.2.1
    have hr := (Rat.cast_le (K := ℝ)).mpr hq
    simpa only [Rat.cast_sub,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hr
  have hnon (n : ℕ) : ((I n).1 : ℝ) < ((I n).2 : ℝ) := by
    exact_mod_cast (nestedRationalInterval test initial hinit hcomplete n).property.2.2.1
  have hsub (n : ℕ) : K (n+1) ⊆ K n := by
    have h := nestedRationalInterval_accepts test initial hinit hcomplete n
    exact Icc_subset_Icc (by exact_mod_cast h.1.le) (by exact_mod_cast h.2.2.1.le)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hsub
    (fun n => nonempty_Icc.mpr (hnon n).le) isCompact_Icc (fun _ => isClosed_Icc)
  have hx' := mem_iInter.mp hx
  have hm (n : ℕ) : (nestedRationalMidpoint test initial hinit hcomplete n : ℝ) ∈ K n := by
    have he : (nestedRationalMidpoint test initial hinit hcomplete n : ℝ) = (((I n).1 : ℝ)+((I n).2 : ℝ))/2 := by
      simp [nestedRationalMidpoint, I]
    rw [he]
    exact ⟨by linarith only [hnon n],by linarith only [hnon n]⟩
  have happ (n : ℕ) : |(nestedRationalMidpoint test initial hinit hcomplete (n+1) : ℝ)-x| ≤ (1/2)^(n+1) := by
    rw [← Real.dist_eq]
    exact (Real.dist_le_of_mem_Icc (hm (n+1)) (hx' (n+1))).trans (hlen n)
  have hpow : Tendsto (fun n : ℕ => (1/2 : ℝ)^(n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
  refine ⟨x,⟨hx',happ,?_⟩,?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact happ n) hpow
  · intro y hy
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    exact ge_of_tendsto' hpow (fun n => (Real.dist_le_of_mem_Icc (hy.1 (n+1)) (hx' (n+1))).trans (hlen n))

end PeriodicAcoustic
