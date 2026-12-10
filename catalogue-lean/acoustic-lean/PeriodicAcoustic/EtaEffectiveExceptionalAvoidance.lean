import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Finite rational interval unions for the positive-measure construction in
Class 116. The open sets may record strict spectral and polynomial tests. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

namespace PeriodicAcoustic

/-- The union encoded by a finite list of rational left and right endpoints. -/
def rationalClosedUnion (F : Finset (ℚ × ℚ)) : Set ℝ :=
  ⋃ p ∈ F, Icc (p.1 : ℝ) (p.2 : ℝ)

theorem rationalClosedUnion_isCompact (F : Finset (ℚ × ℚ)) : IsCompact (rationalClosedUnion F) := by
  unfold rationalClosedUnion
  exact F.finite_toSet.isCompact_biUnion fun _ _ => isCompact_Icc

/-- Merging intersecting closed intervals yields a disjoint finite rational
representation of the same set, including when two intervals share an endpoint. -/
theorem exists_disjoint_rationalClosedUnion (F : Finset (ℚ × ℚ))
    (hF : ∀ p ∈ F, p.1 < p.2) :
    ∃ G : Finset (ℚ × ℚ), (∀ p ∈ G, p.1 < p.2) ∧
      (∀ p ∈ G, ∀ r ∈ G, p ≠ r → Disjoint (Icc (p.1 : ℝ) (p.2 : ℝ)) (Icc (r.1 : ℝ) (r.2 : ℝ))) ∧
      rationalClosedUnion G = rationalClosedUnion F := by
  classical
  suffices hnorm : ∀ n : ℕ, ∀ F : Finset (ℚ × ℚ), F.card < n → (∀ p ∈ F, p.1 < p.2) →
      ∃ G : Finset (ℚ × ℚ), (∀ p ∈ G, p.1 < p.2) ∧
        (∀ p ∈ G, ∀ r ∈ G, p ≠ r → Disjoint (Icc (p.1 : ℝ) (p.2 : ℝ)) (Icc (r.1 : ℝ) (r.2 : ℝ))) ∧
        rationalClosedUnion G = rationalClosedUnion F from hnorm (F.card+1) F (Nat.lt_succ_self _) hF
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F hFn hF
    by_cases hd : ∀ p ∈ F, ∀ r ∈ F, p ≠ r →
        Disjoint (Icc (p.1 : ℝ) (p.2 : ℝ)) (Icc (r.1 : ℝ) (r.2 : ℝ))
    · exact ⟨F,hF,hd,rfl⟩
    push Not at hd
    obtain ⟨p,hp,r,hr,hpr,hInt⟩ := hd
    obtain ⟨x,hxp,hxr⟩ := not_disjoint_iff.mp hInt
    let m : ℚ × ℚ := (min p.1 r.1,max p.2 r.2)
    have hm : m.1 < m.2 := (min_le_left _ _).trans_lt ((hF p hp).trans_le (le_max_left _ _))
    have hmerge : Icc (m.1 : ℝ) (m.2 : ℝ) = Icc (p.1 : ℝ) (p.2 : ℝ) ∪ Icc (r.1 : ℝ) (r.2 : ℝ) := by
      simpa only [m, Rat.cast_min, Rat.cast_max] using
        (Icc_union_Icc' (hxr.1.trans hxp.2) (hxp.1.trans hxr.2)).symm
    let G := insert m ((F.erase p).erase r)
    have hr' : r ∈ F.erase p := Finset.mem_erase.mpr ⟨hpr.symm,hr⟩
    have hcard : G.card < F.card := by
      have h₁ := Finset.card_erase_lt_of_mem hp
      have h₂ := Finset.card_erase_lt_of_mem hr'
      have h₃ := Finset.card_insert_le m ((F.erase p).erase r)
      dsimp only [G]
      omega
    have hG (u : ℚ × ℚ) (hu : u ∈ G) : u.1 < u.2 := by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hm
      · exact hF u ((Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2)
    have he : rationalClosedUnion G = rationalClosedUnion F := by
      apply Subset.antisymm
      · intro y hy
        obtain ⟨u,hu,hyu⟩ := mem_iUnion₂.mp hy
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rw [hmerge] at hyu
          exact hyu.elim (fun hy => mem_iUnion₂.mpr ⟨p,hp,hy⟩) (fun hy => mem_iUnion₂.mpr ⟨r,hr,hy⟩)
        · exact mem_iUnion₂.mpr ⟨u,(Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2,hyu⟩
      · intro y hy
        obtain ⟨u,hu,hyu⟩ := mem_iUnion₂.mp hy
        by_cases h₁ : u = p
        · exact mem_iUnion₂.mpr ⟨m,Finset.mem_insert_self _ _,hmerge.symm ▸ Or.inl (h₁ ▸ hyu)⟩
        by_cases h₂ : u = r
        · exact mem_iUnion₂.mpr ⟨m,Finset.mem_insert_self _ _,hmerge.symm ▸ Or.inr (h₂ ▸ hyu)⟩
        exact mem_iUnion₂.mpr ⟨u,Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨h₂,Finset.mem_erase.mpr ⟨h₁,hu⟩⟩),hyu⟩
    obtain ⟨H,hH,hh,hu⟩ := ih F.card hFn G hcard hG
    exact ⟨H,hH,hh,hu.trans he⟩

theorem rationalClosedUnion_volume_interior (F : Finset (ℚ × ℚ)) :
    volume (interior (rationalClosedUnion F)) = volume (rationalClosedUnion F) := by
  let K := rationalClosedUnion F
  let Ends : Set ℝ := (fun p : ℚ × ℚ => (p.1 : ℝ)) '' (F : Set (ℚ × ℚ)) ∪
    (fun p : ℚ × ℚ => (p.2 : ℝ)) '' (F : Set (ℚ × ℚ))
  have hf : Ends.Finite := (F.finite_toSet.image _).union (F.finite_toSet.image _)
  have hEnds : K \ interior K ⊆ Ends := by
    intro x hx
    obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp hx.1
    by_cases h₀ : x = (p.1 : ℝ)
    · exact Or.inl ⟨p,hp,h₀.symm⟩
    by_cases h₁ : x = (p.2 : ℝ)
    · exact Or.inr ⟨p,hp,h₁.symm⟩
    exfalso
    apply hx.2
    have hsub : Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ K := fun y hy =>
      mem_iUnion₂.mpr ⟨p,hp,Ioo_subset_Icc_self hy⟩
    exact (interior_maximal hsub isOpen_Ioo) ⟨lt_of_le_of_ne hx'.1 (Ne.symm h₀),lt_of_le_of_ne hx'.2 h₁⟩
  have hnull : volume (K \ interior K) = 0 := measure_mono_null hEnds (hf.countable.measure_zero volume)
  have he : K \ (K \ interior K) = interior K :=
    sdiff_sdiff_cancel_left interior_subset
  rw [← he, measure_sdiff_null hnull]

/-- A strict lower bound for the measure of an open set is attained by a
finite union of nondegenerate closed rational intervals lying inside it. -/
theorem exists_rationalClosedUnion_subset_measure_gt {U : Set ℝ} (hU : IsOpen U)
    {m : ℝ≥0∞} (hm : m < volume U) :
    ∃ F : Finset (ℚ × ℚ), (∀ p ∈ F, p.1 < p.2 ∧ Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ U) ∧
      m < volume (rationalClosedUnion F) := by
  classical
  obtain ⟨K,hKU,hK,hKm⟩ := hU.exists_lt_isCompact hm
  let W : Set (ℚ × ℚ) := {p | p.1 < p.2 ∧ Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ U}
  have hc : K ⊆ ⋃ p : W, Ioo ((p : ℚ × ℚ).1 : ℝ) ((p : ℚ × ℚ).2 : ℝ) := by
    intro x hx
    obtain ⟨a,b,haxb,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds (hKU hx))
    obtain ⟨r,har,hrx⟩ := exists_rat_btwn haxb.1
    obtain ⟨s,hxs,hsb⟩ := exists_rat_btwn haxb.2
    have hrs : r < s := by exact_mod_cast hrx.trans hxs
    have hsub : Icc (r : ℝ) (s : ℝ) ⊆ U := fun _ hy =>
      hab ⟨har.trans_le hy.1,hy.2.trans_lt hsb⟩
    exact mem_iUnion.mpr ⟨⟨(r,s),hrs,hsub⟩,hrx,hxs⟩
  obtain ⟨G,hG⟩ := hK.elim_finite_subcover
    (fun p : W => Ioo ((p : ℚ × ℚ).1 : ℝ) ((p : ℚ × ℚ).2 : ℝ)) (fun _ => isOpen_Ioo) hc
  let F : Finset (ℚ × ℚ) := G.image Subtype.val
  refine ⟨F,?_,hKm.trans_le (measure_mono ?_)⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  · intro x hx
    obtain ⟨p,hp,hpx⟩ := mem_iUnion₂.mp (hG hx)
    exact mem_iUnion₂.mpr ⟨p.val,Finset.mem_image.mpr ⟨p,hp,rfl⟩,Ioo_subset_Icc_self hpx⟩

/-- A positive lower bound on the retained fractions guarantees a closed,
positive-measure intersection of nested finite rational interval unions.
At stage n+1 every interval lies in the previous interior and passes the
open test U n. The sets where a stage fails may be null relative to the
initial union. -/
theorem exists_nested_rationalClosedUnion_avoiding_null_tests
    (F₀ : Finset (ℚ × ℚ)) (h₀ : 0 < volume (rationalClosedUnion F₀))
    (U : ℕ → Set ℝ) (hU : ∀ n, IsOpen (U n))
    (hfull : ∀ n, volume (rationalClosedUnion F₀ \ U n) = 0)
    (q : ℕ → ℝ≥0∞) (hq : ∀ n, q n < 1) {c : ℝ≥0∞} (hc : 0 < c)
    (hprod : ∀ n, c ≤ ∏ j ∈ Finset.range n, q j) :
    ∃ F : ℕ → Finset (ℚ × ℚ), F 0 = F₀ ∧
      (∀ n, (∀ p ∈ F (n+1), p.1 < p.2 ∧
          Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ interior (rationalClosedUnion (F n)) ∩ U n) ∧
        q n * volume (rationalClosedUnion (F n)) ≤ volume (rationalClosedUnion (F (n+1)))) ∧
      IsClosed (⋂ n, rationalClosedUnion (F n)) ∧
      (⋂ n, rationalClosedUnion (F n)) ⊆ (rationalClosedUnion F₀ ∩ ⋂ n, U n) ∧
      c * volume (rationalClosedUnion F₀) ≤ volume (⋂ n, rationalClosedUnion (F n)) ∧
      0 < volume (⋂ n, rationalClosedUnion (F n)) := by
  classical
  let J := rationalClosedUnion F₀
  let St := {F : Finset (ℚ × ℚ) // rationalClosedUnion F ⊆ J}
  have hJfin : volume J ≠ ∞ := (rationalClosedUnion_isCompact F₀).measure_lt_top.ne
  have step (n : ℕ) (F : St) : ∃ G : St,
      (∀ p ∈ G.val, p.1 < p.2 ∧ Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ interior (rationalClosedUnion F.val) ∩ U n) ∧
      q n * volume (rationalClosedUnion F.val) ≤ volume (rationalClosedUnion G.val) := by
    let K := rationalClosedUnion F.val
    let V := interior K ∩ U n
    by_cases hz : volume K = 0
    · refine ⟨⟨∅,by simp [rationalClosedUnion]⟩,by simp,?_⟩
      change q n * volume K ≤ volume (rationalClosedUnion ∅)
      simp [hz]
    have hsub : interior K \ U n ⊆ J \ U n := sdiff_subset_sdiff (interior_subset.trans F.property) Subset.rfl
    have hnull : volume (interior K \ U n) = 0 := measure_mono_null hsub (hfull n)
    have hv : volume V = volume K := by
      have he : interior K \ (interior K \ U n) = V := by ext x; simp [V]
      rw [← he,measure_sdiff_null hnull,rationalClosedUnion_volume_interior]
    have hfin : volume K ≠ ∞ := ne_top_of_le_ne_top hJfin (measure_mono F.property)
    have hm : q n * volume K < volume V := by
      rw [hv]
      simpa only [one_mul] using ENNReal.mul_lt_mul_left hz hfin (hq n)
    obtain ⟨G,hG,hV⟩ := exists_rationalClosedUnion_subset_measure_gt (isOpen_interior.inter (hU n)) hm
    have hGJ : rationalClosedUnion G ⊆ J := by
      intro x hx
      obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
      exact F.property (interior_subset ((hG p hp).2 hxp).1)
    exact ⟨⟨G,hGJ⟩,hG,hV.le⟩
  let state (n : ℕ) : St := Nat.rec ⟨F₀,Subset.rfl⟩ (fun n F => Classical.choose (step n F)) n
  let F (n : ℕ) := (state n).val
  let K (n : ℕ) := rationalClosedUnion (F n)
  have hs (n : ℕ) := Classical.choose_spec (step n (state n))
  have hsub (n : ℕ) : K (n+1) ⊆ interior (K n) ∩ U n := by
    intro x hx
    obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
    exact (hs n).1 p hp |>.2 hxp
  have hanti : Antitone K := antitone_nat_of_succ_le (fun n => (hsub n).trans (inter_subset_left.trans interior_subset))
  have hbound : ∀ n, (∏ j ∈ Finset.range n, q j) * volume J ≤ volume (K n) := by
    intro n
    induction n with
    | zero => simp [K,F,state,J]
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_comm _ (q n), mul_assoc]
      exact (mul_le_mul_right ih (q n)).trans (hs n).2
  have hvolume : c * volume J ≤ volume (⋂ n, K n) := by
    rw [hanti.measure_iInter (fun n => ((rationalClosedUnion_isCompact (F n)).isClosed.measurableSet).nullMeasurableSet)
      ⟨0,hJfin⟩]
    exact le_iInf fun n => (mul_le_mul_left (hprod n) (volume J)).trans (hbound n)
  refine ⟨F,rfl,hs,isClosed_iInter (fun n => (rationalClosedUnion_isCompact (F n)).isClosed),?_,
    hvolume,(ENNReal.mul_pos hc.ne' h₀.ne').trans_le hvolume⟩
  · intro x hx
    exact ⟨mem_iInter.mp hx 0,mem_iInter.mpr fun n => (hsub n (mem_iInter.mp hx (n+1))).2⟩

/-- The paper's n+1-st stage retains the fraction 1 - 2^(-n-3). -/
def etaRetainedFraction (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1-(1/8)*(1/2)^n)

private theorem half_pow_le_one (n : ℕ) : (1/2 : ℝ)^n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem etaRetainedFraction_lt_one (n : ℕ) : etaRetainedFraction n < 1 := by
  have hm : (1-(1/8)*(1/2)^n : ℝ) < 1 := by
    exact sub_lt_self _ (mul_pos (by norm_num) (pow_pos (by norm_num) _))
  simpa only [etaRetainedFraction, ENNReal.ofReal_one] using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1) |>.mpr hm

/-- At least three quarters of the initial measure survives all finite stages
of the prescribed geometric loss schedule. -/
theorem etaRetainedFraction_partial_product (n : ℕ) :
    ENNReal.ofReal (3/4) ≤ ∏ j ∈ Finset.range n, etaRetainedFraction j := by
  let q (j : ℕ) : ℝ := 1-(1/8)*(1/2)^j
  have hq (j : ℕ) : 0 ≤ q j := by dsimp [q]; nlinarith only [half_pow_le_one j]
  have hprod (n : ℕ) : 3/4+(1/4)*(1/2)^n ≤ ∏ j ∈ Finset.range n, q j := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.prod_range_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (hq n))
      rw [pow_succ]
      have hp : 0 ≤ (1/2 : ℝ)^n * (1-(1/2)^n) :=
        mul_nonneg (pow_nonneg (by norm_num) _) (sub_nonneg.mpr (half_pow_le_one n))
      dsimp [q]
      nlinarith only [hp]
  have hbase : (3/4 : ℝ) ≤ 3/4+(1/4)*(1/2)^n :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  rw [show (∏ j ∈ Finset.range n, etaRetainedFraction j) = ENNReal.ofReal (∏ j ∈ Finset.range n, q j) from
    (ENNReal.ofReal_prod_of_nonneg (fun j _ => hq j)).symm]
  exact ENNReal.ofReal_le_ofReal (hbase.trans (hprod n))

end PeriodicAcoustic
