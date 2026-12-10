import PeriodicAcoustic.Class67AnalyticExceptions

/-! Analytic eigenbranches give finite exceptional scales using an
all-energy anchor and a common high-energy cutoff. -/

noncomputable section

open Set Filter

namespace PeriodicAcoustic.Class71

open Class67

private theorem optical_finite_branch_equalities {I J : Set ℝ} (hI : IsPreconnected I)
    (hJ : IsCompact J) (hJI : J ⊆ I) {f g : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f I) (hg : AnalyticOnNhd ℝ g I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hneq : f t₀ ≠ g t₀) :
    {t ∈ J | f t = g t}.Finite := by
  have hD := (hf.eqOn_or_eventually_ne_of_preconnected hg hI).resolve_left
    (fun h => hneq (h ht₀))
  have hDisc : IsDiscrete {t ∈ J | f t = g t} :=
    (isDiscrete_of_codiscreteWithin hD).mono (fun _ ht => ⟨ht.2,hJI ht.1⟩)
  let S : Set J := {t | f t = g t}
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have hS : IsClosed S := isClosed_eq
    ((hf.continuousOn.mono hJI).domRestrict) ((hg.continuousOn.mono hJI).domRestrict)
  have hEq : Subtype.val '' S = {t ∈ J | f t = g t} := by
    ext t
    exact ⟨fun ⟨x,hx,hxt⟩ => hxt ▸ ⟨x.property,hx⟩,fun ht => ⟨⟨t,ht.1⟩,ht.2,rfl⟩⟩
  have hComp : IsCompact {t ∈ J | f t = g t} := hEq ▸ hS.isCompact.image continuous_subtype_val
  exact hComp.finite hDisc

/-- For each candidate anchor branch, its own omitted phase supplies
the analytically distinct comparison branches. -/
theorem opticalFlatScales_finite_of_analyticLists
    (A : ℝ → Field) {I : Set ℝ} (hI : IsPreconnected I) (hJ : Icc (0 : ℝ) 1 ⊆ I)
    (k₀ : Phase) (L : ∀ k : Phase, AnalyticFibreList A I k)
    (hAnchor : NoFlatOn (A 0) univ) (C M : ℝ) (hC : 0 ≤ C)
    (hFinite : ∀ k B, {i | (L k).branch i 0 ≤ B}.Finite)
    (hNonneg : ∀ k i t, t ∈ Icc (0 : ℝ) 1 → 0 ≤ (L k).branch i t)
    (hSpeed : ∀ k i t, t ∈ Icc (0 : ℝ) 1 →
      |deriv ((L k).branch i) t| ≤ C*(1+(L k).branch i t))
    (hHigh : ∀ t ∈ Icc (0 : ℝ) 1, NoFlatOn (A t) (Ioi M)) :
    {t ∈ Icc (0 : ℝ) 1 | ∃ E, Flat (A t) E}.Finite := by
  let B := (1+M)*Real.exp C-1
  let S : Set ℕ := {i | (L k₀).branch i 0 ≤ B}
  have h0 : (0 : ℝ) ∈ I := hJ (left_mem_Icc.mpr zero_le_one)
  choose k hOmit using (fun i : ℕ => hAnchor ((L k₀).branch i 0) (mem_univ _))
  have hNe (i j : ℕ) : (L k₀).branch i 0 ≠ (L (k i)).branch j 0 := by
    intro he
    exact hOmit i (((L (k i)).enumerates 0 h0 _).mpr ⟨j,he.symm⟩)
  let T (i : ℕ) : Set ℕ := {j | (L (k i)).branch j 0 ≤ B}
  have hEq (i j : ℕ) :
      {t ∈ Icc (0 : ℝ) 1 | (L k₀).branch i t = (L (k i)).branch j t}.Finite :=
    optical_finite_branch_equalities hI isCompact_Icc hJ ((L k₀).analytic i)
      ((L (k i)).analytic j) h0 (hNe i j)
  have hUnion :
      (⋃ i ∈ S, ⋃ j ∈ T i, {t ∈ Icc (0 : ℝ) 1 | (L k₀).branch i t = (L (k i)).branch j t}).Finite :=
    (hFinite k₀ B).biUnion (fun i _ => (hFinite (k i) B).biUnion (fun j _ => hEq i j))
  refine hUnion.subset ?_
  rintro t ⟨ht,E,hFlat⟩
  have hE : E ≤ M := le_of_not_gt (fun h => (noFlatOn_iff_not_flat _ _).mp (hHigh t ht) E h hFlat)
  obtain ⟨i,hi⟩ := ((L k₀).enumerates t (hJ ht) E).mp (hFlat k₀)
  obtain ⟨j,hj⟩ := ((L (k i)).enumerates t (hJ ht) E).mp (hFlat (k i))
  have hL (p : Phase) (h : ℕ) (hle : (L p).branch h t ≤ M) : (L p).branch h 0 ≤ B :=
    branch_anchor_le_of_relativeSpeed ((L p).branch h) C M hC
      (fun x hx => ((L p).analytic h x (hJ hx)).differentiableAt) (hNonneg p h) (hSpeed p h) ht hle
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hL k₀ i (hi.trans_le hE),
    mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hL (k i) j (hj.trans_le hE),ht,hi.trans hj.symm⟩⟩⟩⟩

end PeriodicAcoustic.Class71

