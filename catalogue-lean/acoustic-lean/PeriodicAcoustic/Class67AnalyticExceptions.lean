import PeriodicAcoustic.GenericAnchor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Finite exceptional parameters from the analytic eigenbranch and
relative speed inputs of the Class 67 continuation argument. -/

noncomputable section

open Set Filter

namespace PeriodicAcoustic.Class67

private theorem finite_branch_equalities {I J : Set ℝ} (hI : IsPreconnected I)
    (hJ : IsCompact J) (hJI : J ⊆ I) {f g : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f I) (hg : AnalyticOnNhd ℝ g I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hneq : f t₀ ≠ g t₀) :
    {t ∈ J | f t = g t}.Finite := by
  have hD := (hf.eqOn_or_eventually_ne_of_preconnected hg hI).resolve_left
    (fun h => hneq (h ht₀))
  have hDisc : IsDiscrete {t ∈ J | f t = g t} :=
    (isDiscrete_of_codiscreteWithin hD).mono (fun _ ht => ⟨ht.2, hJI ht.1⟩)
  let S : Set J := {t | f t = g t}
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have hS : IsClosed S := isClosed_eq
    ((hf.continuousOn.mono hJI).domRestrict) ((hg.continuousOn.mono hJI).domRestrict)
  have hEq : Subtype.val '' S = {t ∈ J | f t = g t} := by
    ext t
    exact ⟨fun ⟨x, hx, hxt⟩ => hxt ▸ ⟨x.property, hx⟩,
      fun ht => ⟨⟨t,ht.1⟩,ht.2,rfl⟩⟩
  have hComp : IsCompact {t ∈ J | f t = g t} := hEq ▸ hS.isCompact.image continuous_subtype_val
  exact hComp.finite hDisc

/-- A branch which enters the bounded window at some path parameter
starts below an explicit cutoff at the anchor. -/
theorem branch_anchor_le_of_relativeSpeed (f : ℝ → ℝ) (C M : ℝ) (hC : 0 ≤ C)
    (hDiff : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f x)
    (hNonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hSpeed : ∀ x ∈ Icc (0 : ℝ) 1, |deriv f x| ≤ C * (1 + f x))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hM : f t ≤ M) :
    f 0 ≤ (1 + M) * Real.exp C - 1 := by
  let g (x : ℝ) := Real.log (1 + f x)
  let d (x : ℝ) := deriv f x / (1 + f x)
  have hPos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < 1 + f x :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (hNonneg x hx))
  have hD (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivAt g (d x) x := by
    have h := (Real.hasDerivAt_log (hPos x hx).ne').comp x ((hDiff x hx).hasDerivAt.const_add 1)
    exact h.congr_deriv (g' := d x) (by simp [d, div_eq_mul_inv, mul_comm])
  have hB (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : ‖d x‖ ≤ C := by
    have hx' := Ico_subset_Icc_self hx
    rw [Real.norm_eq_abs, show d x = deriv f x / (1 + f x) from rfl,
      abs_div, abs_of_pos (hPos x hx')]
    exact (div_le_iff₀ (hPos x hx')).mpr (hSpeed x hx')
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (hD x hx).hasDerivWithinAt) hB t ht
  have hCT : C * (t - 0) ≤ C := by rw [sub_zero]; simpa using mul_le_mul_of_nonneg_left ht.2 hC
  have hLog : g 0 ≤ g t + C := by
    rw [Real.norm_eq_abs] at h
    linarith only [neg_abs_le (g t - g 0), h.trans hCT]
  have hExp := Real.exp_le_exp.mpr hLog
  dsimp only [g] at hExp
  rw [Real.exp_add, Real.exp_log (hPos 0 (left_mem_Icc.mpr zero_le_one)),
    Real.exp_log (hPos t ht)] at hExp
  have he := mul_le_mul_of_nonneg_right (show 1 + f t ≤ 1 + M by linarith) (Real.exp_pos C).le
  linarith only [hExp.trans he]

/-- Analytic eigenbranches with finite anchor sublevels and a common
relative derivative bound have finitely many flat parameters in each
bounded energy window of the unit path. -/
theorem flatParameters_finite_of_analyticLists (A : ℝ → Field) {I : Set ℝ}
    (hI : IsPreconnected I) (hJ : Icc (0 : ℝ) 1 ⊆ I)
    {k₀ k₁ : Phase} (L : AnalyticFibreList A I k₀) (R : AnalyticFibreList A I k₁)
    (hSep : SeparatedFibres (A 0) k₀ k₁) (C M : ℝ) (hC : 0 ≤ C)
    (hLfinite : ∀ B : ℝ, {i | L.branch i 0 ≤ B}.Finite)
    (hRfinite : ∀ B : ℝ, {i | R.branch i 0 ≤ B}.Finite)
    (hLpos : ∀ i x, x ∈ Icc (0 : ℝ) 1 → 0 ≤ L.branch i x)
    (hRpos : ∀ i x, x ∈ Icc (0 : ℝ) 1 → 0 ≤ R.branch i x)
    (hLspeed : ∀ i x, x ∈ Icc (0 : ℝ) 1 → |deriv (L.branch i) x| ≤ C * (1 + L.branch i x))
    (hRspeed : ∀ i x, x ∈ Icc (0 : ℝ) 1 → |deriv (R.branch i) x| ≤ C * (1 + R.branch i x)) :
    {t ∈ Icc (0 : ℝ) 1 | ∃ E ≤ M, Flat (A t) E}.Finite := by
  let B := (1 + M) * Real.exp C - 1
  let S : Set ℕ := {i | L.branch i 0 ≤ B}
  let T : Set ℕ := {i | R.branch i 0 ≤ B}
  have h0 : (0 : ℝ) ∈ I := hJ (left_mem_Icc.mpr zero_le_one)
  have hEq (i j : ℕ) : {t ∈ Icc (0 : ℝ) 1 | L.branch i t = R.branch j t}.Finite := by
    apply finite_branch_equalities hI isCompact_Icc hJ (L.analytic i) (R.analytic j) h0
    intro h
    exact hSep _ ⟨(L.enumerates _ h0 _).mpr ⟨i,h⟩, (R.enumerates _ h0 _).mpr ⟨j,rfl⟩⟩
  have hUnion : (⋃ i ∈ S, ⋃ j ∈ T, {t ∈ Icc (0 : ℝ) 1 | L.branch i t = R.branch j t}).Finite :=
    (hLfinite B).biUnion (fun i _ => (hRfinite B).biUnion (fun j _ => hEq i j))
  refine hUnion.subset ?_
  rintro t ⟨ht,E,hE,hFlat⟩
  obtain ⟨i,hi⟩ := (L.enumerates t (hJ ht) E).mp (hFlat k₀)
  obtain ⟨j,hj⟩ := (R.enumerates t (hJ ht) E).mp (hFlat k₁)
  have hiS : i ∈ S := branch_anchor_le_of_relativeSpeed (L.branch i) C M hC
    (fun x hx => (L.analytic i x (hJ hx)).differentiableAt) (hLpos i) (hLspeed i)
    ht (hi.trans_le hE)
  have hjT : j ∈ T := branch_anchor_le_of_relativeSpeed (R.branch j) C M hC
    (fun x hx => (R.analytic j x (hJ hx)).differentiableAt) (hRpos j) (hRspeed j)
    ht (hj.trans_le hE)
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiS, mem_iUnion.mpr ⟨j,
    mem_iUnion.mpr ⟨hjT, ht, hi.trans hj.symm⟩⟩⟩⟩

/-- The common high-energy cutoff turns the bounded-window statement
into finite exceptions for all real energies on the path. -/
theorem flatParameters_finite_of_analyticLists_and_highEnergy (A : ℝ → Field) {I : Set ℝ}
    (hI : IsPreconnected I) (hJ : Icc (0 : ℝ) 1 ⊆ I)
    {k₀ k₁ : Phase} (L : AnalyticFibreList A I k₀) (R : AnalyticFibreList A I k₁)
    (hSep : SeparatedFibres (A 0) k₀ k₁) (C M : ℝ) (hC : 0 ≤ C)
    (hLfinite : ∀ B : ℝ, {i | L.branch i 0 ≤ B}.Finite)
    (hRfinite : ∀ B : ℝ, {i | R.branch i 0 ≤ B}.Finite)
    (hLpos : ∀ i x, x ∈ Icc (0 : ℝ) 1 → 0 ≤ L.branch i x)
    (hRpos : ∀ i x, x ∈ Icc (0 : ℝ) 1 → 0 ≤ R.branch i x)
    (hLspeed : ∀ i x, x ∈ Icc (0 : ℝ) 1 → |deriv (L.branch i) x| ≤ C * (1 + L.branch i x))
    (hRspeed : ∀ i x, x ∈ Icc (0 : ℝ) 1 → |deriv (R.branch i) x| ≤ C * (1 + R.branch i x))
    (hHigh : ∀ t ∈ Icc (0 : ℝ) 1, NoFlatOn (A t) (Ioi M)) :
    {t ∈ Icc (0 : ℝ) 1 | ∃ E, Flat (A t) E}.Finite := by
  refine (flatParameters_finite_of_analyticLists A hI hJ L R hSep C M hC hLfinite hRfinite
    hLpos hRpos hLspeed hRspeed).subset ?_
  rintro t ⟨ht,E,hE⟩
  refine ⟨ht,E,?_,hE⟩
  exact le_of_not_gt (fun h => (noFlatOn_iff_not_flat _ _).mp (hHigh t ht) E h hE)

end PeriodicAcoustic.Class67
