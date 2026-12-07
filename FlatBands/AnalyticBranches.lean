import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Monotone

/-!
# Scalar analytic branch continuation

The spectral input is a finite local list of analytic eigenvalue branches.
The lemmas below handle matching a chosen branch at crossings and continuing
its germ through a finite parameter endpoint.
-/

namespace FlatBands

open Set Filter
open scoped Topology BigOperators

/-- A scalar real-analytic selection from a family of spectral sets. -/
def IsAnalyticBranchOn (fiber : ℝ → Set ℝ) (J : Set ℝ) (f : ℝ → ℝ) : Prop :=
  AnalyticOnNhd ℝ f J ∧ ∀ x ∈ J, f x ∈ fiber x

/-- Local finite analytic descriptions near spectral points in an open parameter set. -/
def HasLocalAnalyticClusters (fiber : ℝ → Set ℝ) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ∀ E ∈ fiber s,
    ∃ (r δ : ℝ) (branches : Finset (ℝ → ℝ)),
      0 < r ∧ 0 < δ ∧ Ioo (s - r) (s + r) ⊆ I ∧
      (∀ g ∈ branches, IsAnalyticBranchOn fiber (Ioo (s - r) (s + r)) g) ∧
      ∀ t ∈ Ioo (s - r) (s + r), ∀ e ∈ fiber t, |e - E| < δ →
        ∃ g ∈ branches, e = g t

/-- A scalar analytic selection from finitely many analytic functions agrees with
one member throughout the interval. -/
theorem analytic_eqOn_one_of_finite {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Ioo a b)) (branches : Finset (ℝ → ℝ))
    (hg : ∀ g ∈ branches, AnalyticOnNhd ℝ g (Ioo a b))
    (hcover : ∀ t ∈ Ioo a b, ∃ g ∈ branches, f t = g t) :
    ∃ g ∈ branches, EqOn f g (Ioo a b) := by
  classical
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.mpr hab
  by_contra hnone
  have hdiffer : ∀ g ∈ branches, ∀ᶠ t in 𝓝[≠] t₀, f t ≠ g t := by
    intro g hgmem
    rcases (hf t₀ ht₀).eventually_eq_or_eventually_ne (hg g hgmem t₀ ht₀) with
      heq | hne
    · exact False.elim (hnone ⟨g, hgmem,
        hf.eqOn_of_preconnected_of_eventuallyEq (hg g hgmem)
          isPreconnected_Ioo ht₀ heq⟩)
    · exact hne
  have hlocal : ∀ᶠ t in 𝓝[≠] t₀, t ∈ Ioo a b :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht₀)
  have hfalse : ∀ᶠ t in 𝓝[≠] t₀, False := by
    filter_upwards [hlocal, (Filter.eventually_all_finset branches).2 hdiffer] with t ht hne
    obtain ⟨g, hgmem, heq⟩ := hcover t ht
    exact hne g hgmem heq
  obtain ⟨_, h⟩ := hfalse.exists
  exact h

/-- A local analytic branch with a finite left limit that belongs to the endpoint
fibre extends through that endpoint. -/
theorem analyticBranch_extend_right {fiber : ℝ → Set ℝ} {I : Set ℝ}
    (hclusters : HasLocalAnalyticClusters fiber I) {a b E : ℝ} (hab : a < b)
    (hb : b ∈ I) (hE : E ∈ fiber b) {f : ℝ → ℝ}
    (hf : IsAnalyticBranchOn fiber (Ioo a b) f) (hlim : Tendsto f (𝓝[<] b) (𝓝 E)) :
    ∃ (c : ℝ) (F : ℝ → ℝ), b < c ∧ Ioo b c ⊆ I ∧
      IsAnalyticBranchOn fiber (Ioo a c) F ∧ EqOn F f (Ioo a b) := by
  obtain ⟨r, δ, branches, hr, hδ, hsub, hbranches, hcover⟩ := hclusters b hb E hE
  have hclose : ∀ᶠ t in 𝓝[<] b, |f t - E| < δ := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hlim.eventually (Metric.ball_mem_nhds E hδ)
  obtain ⟨a₀, ha₀, htail⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hclose
  let d := max a (max (b - r) a₀)
  have had : a ≤ d := le_max_left ..
  have hrd : b - r ≤ d := (le_max_left ..).trans (le_max_right ..)
  have h₀d : a₀ ≤ d := (le_max_right ..).trans (le_max_right ..)
  have hdb : d < b := max_lt hab (max_lt (sub_lt_self b hr) ha₀)
  have hleft : Ioo d b ⊆ Ioo a b := Ioo_subset_Ioo_left had
  have hright : Ioo d b ⊆ Ioo (b - r) (b + r) :=
    Ioo_subset_Ioo hrd (le_add_of_nonneg_right hr.le)
  obtain ⟨g, hgmem, hagree⟩ := analytic_eqOn_one_of_finite hdb (hf.1.mono hleft)
    branches (fun g hgmem => (hbranches g hgmem).1.mono hright) (by
      intro t ht
      exact hcover t (hright ht) (f t) (hf.2 t (hleft ht))
        (htail ⟨h₀d.trans_lt ht.1, ht.2⟩))
  let F (t : ℝ) := if t < b then f t else g t
  have hrg : IsAnalyticBranchOn fiber (Ioo (b - r) (b + r)) g := hbranches g hgmem
  refine ⟨b + r, F, lt_add_of_pos_right b hr, (Ioo_subset_Ioo_left (sub_le_self b hr.le)).trans hsub,
    ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    by_cases htb : t < b
    · apply (hf.1 t ⟨ht.1, htb⟩).congr
      filter_upwards [Iio_mem_nhds htb] with x hx
      simp [F, show x < b from hx]
    · apply (hrg.1 t ⟨(sub_lt_self b hr).trans_le (le_of_not_gt htb), ht.2⟩).congr
      have htd : d < t := hdb.trans_le (le_of_not_gt htb)
      filter_upwards [Ioi_mem_nhds htd] with x hx
      by_cases hxb : x < b
      · simpa [F, hxb] using (hagree ⟨hx, hxb⟩).symm
      · simp [F, hxb]
  · intro t ht
    by_cases htb : t < b
    · simpa [F, htb] using hf.2 t ⟨ht.1, htb⟩
    · simpa [F, htb] using hrg.2 t ⟨(sub_lt_self b hr).trans_le (le_of_not_gt htb), ht.2⟩
  · intro t ht
    simp [F, ht.2]

/-- The derivative identities for a positive affine form pencil imply
monotonicity of the branch and antitonicity after division by its parameter. -/
theorem branch_monotone_and_ratio_antitone {a b base : ℝ} (hbase : base ≤ a)
    {f df : ℝ → ℝ} (hf : ∀ x ∈ Ioo a b, HasDerivAt f (df x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 ≤ df x)
    (hbound : ∀ x ∈ Ioo a b, (x - base) * df x ≤ f x) :
    MonotoneOn f (Ioo a b) ∧ AntitoneOn (fun x => f x / (x - base)) (Ioo a b) := by
  have hquot (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t => f t / (t - base)) ((df x * (x - base) - f x) / (x - base) ^ 2) x := by
    have hx' : 0 < x - base := sub_pos.mpr (hbase.trans_lt hx.1)
    simpa using (hf x hx).fun_div ((hasDerivAt_id x).sub_const base) hx'.ne'
  constructor
  · apply monotoneOn_of_deriv_nonneg (convex_Ioo a b)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    · rw [interior_Ioo]
      exact fun x hx => (hf x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(hf x hx).deriv]
      exact hpos x hx
  · apply antitoneOn_of_deriv_nonpos (convex_Ioo a b)
      (fun x hx => (hquot x hx).continuousAt.continuousWithinAt)
    · rw [interior_Ioo]
      exact fun x hx => (hquot x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(hquot x hx).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by
        simpa only [mul_comm (df x) (x - base)] using hbound x hx))
        (sq_nonneg _)

/-- Monotonicity and the positive-affine ratio estimate rule out a branch
escaping to infinity at a finite right endpoint. -/
theorem bddAbove_branch_values_of_ratio {a b base : ℝ} (hbase : base ≤ a)
    {f : ℝ → ℝ} (hab : a < b) (hmono : MonotoneOn f (Ioo a b))
    (hratio : AntitoneOn (fun x => f x / (x - base)) (Ioo a b)) :
    BddAbove (f '' Ioo a b) := by
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr hab
  let C := max 0 (f s / (s - base))
  have hC : 0 ≤ C := le_max_left ..
  refine ⟨max (f s) (C * (b - base)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxs : x ≤ s
  · exact (hmono hx hs hxs).trans (le_max_left ..)
  · have hpos : 0 < x - base := sub_pos.mpr (hbase.trans_lt hx.1)
    have hle : f x / (x - base) ≤ C :=
      (hratio hs hx (le_of_not_ge hxs)).trans (le_max_right ..)
    exact ((div_le_iff₀ hpos).mp hle).trans
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2.le base) hC).trans (le_max_right ..))

/-- Local finite spectral clusters, closedness at finite left limits, and the
positive affine derivative bounds give scalar continuation to the right.
The hypotheses are properties to be proved for the concrete form pencil. -/
theorem analyticBranch_continue_right {fiber : ℝ → Set ℝ} {a b₀ base : ℝ}
    (hbase : base ≤ a) (hab₀ : a < b₀)
    (hclusters : HasLocalAnalyticClusters fiber (Ioi a))
    (hclosed : ∀ b > a, ∀ f : ℝ → ℝ, ∀ E : ℝ,
      Tendsto f (𝓝[<] b) (𝓝 E) →
        (∀ᶠ x in 𝓝[<] b, f x ∈ fiber x) → E ∈ fiber b)
    (hderiv : ∀ b : ℝ, ∀ f : ℝ → ℝ, IsAnalyticBranchOn fiber (Ioo a b) f →
      ∀ x ∈ Ioo a b, 0 ≤ deriv f x ∧ (x - base) * deriv f x ≤ f x)
    {f₀ : ℝ → ℝ} (hseed : IsAnalyticBranchOn fiber (Ioo a b₀) f₀) :
    ∃ F : ℝ → ℝ, IsAnalyticBranchOn fiber (Ioi a) F ∧ EqOn F f₀ (Ioo a b₀) := by
  classical
  let ends : Set ℝ := {b | b₀ ≤ b ∧
    ∃ f : ℝ → ℝ, IsAnalyticBranchOn fiber (Ioo a b) f ∧ EqOn f f₀ (Ioo a b₀)}
  have hb₀ : b₀ ∈ ends := ⟨le_rfl, f₀, hseed, fun _ _ => rfl⟩
  have hchoose (b : ends) :
      ∃ f : ℝ → ℝ, IsAnalyticBranchOn fiber (Ioo a b.val) f ∧ EqOn f f₀ (Ioo a b₀) :=
    b.prop.2
  choose G hG hagree using hchoose
  have hcompat (b c : ends) : EqOn (G b) (G c) (Ioo a (min b.val c.val)) := by
    have hsubb : Ioo a (min b.val c.val) ⊆ Ioo a b.val :=
      Ioo_subset_Ioo_right (min_le_left ..)
    have hsubc : Ioo a (min b.val c.val) ⊆ Ioo a c.val :=
      Ioo_subset_Ioo_right (min_le_right ..)
    have hsub₀ : Ioo a b₀ ⊆ Ioo a (min b.val c.val) :=
      Ioo_subset_Ioo_right (le_min b.prop.1 c.prop.1)
    obtain ⟨t, ht⟩ := nonempty_Ioo.mpr hab₀
    apply ((hG b).1.mono hsubb).eqOn_of_preconnected_of_eventuallyEq
      ((hG c).1.mono hsubc) isPreconnected_Ioo (hsub₀ ht)
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact (hagree b hx).trans (hagree c hx).symm
  let F (x : ℝ) : ℝ :=
    if hx : ∃ b : ends, x < b.val then G (Classical.choose hx) x else f₀ x
  have hFG (b : ends) : EqOn F (G b) (Ioo a b.val) := by
    intro x hx
    have hw : ∃ c : ends, x < c.val := ⟨b, hx.2⟩
    simp only [F, dif_pos hw]
    exact hcompat (Classical.choose hw) b ⟨hx.1, lt_min (Classical.choose_spec hw) hx.2⟩
  have hFOn {J : Set ℝ} (hcover : ∀ x ∈ J, ∃ b : ends, x ∈ Ioo a b.val) :
      IsAnalyticBranchOn fiber J F := by
    constructor
    · intro x hx
      obtain ⟨b, hxb⟩ := hcover x hx
      apply ((hG b).1 x hxb).congr
      filter_upwards [isOpen_Ioo.mem_nhds hxb] with y hy
      exact (hFG b hy).symm
    · intro x hx
      obtain ⟨b, hxb⟩ := hcover x hx
      rw [hFG b hxb]
      exact (hG b).2 x hxb
  have hFseed : EqOn F f₀ (Ioo a b₀) :=
    (hFG ⟨b₀, hb₀⟩).trans (hagree ⟨b₀, hb₀⟩)
  have hunbounded : ¬ BddAbove ends := by
    intro hbdd
    let b := sSup ends
    have hle : b₀ ≤ b := le_csSup hbdd hb₀
    have hab : a < b := hab₀.trans_le hle
    have hFb : IsAnalyticBranchOn fiber (Ioo a b) F := hFOn (by
      intro x hx
      obtain ⟨c, hc, hxc⟩ := exists_lt_of_lt_csSup ⟨b₀, hb₀⟩ hx.2
      exact ⟨⟨c, hc⟩, hx.1, hxc⟩)
    have hmono := branch_monotone_and_ratio_antitone hbase
      (fun x hx => ((hFb.1 x hx).differentiableAt).hasDerivAt)
      (fun x hx => (hderiv b F hFb x hx).1) (fun x hx => (hderiv b F hFb x hx).2)
    let E := sSup (F '' Ioo a b)
    have hlim : Tendsto F (𝓝[<] b) (𝓝 E) :=
      MonotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr hab) hmono.1
        (bddAbove_branch_values_of_ratio hbase hab hmono.1 hmono.2)
    have hevent : ∀ᶠ x in 𝓝[<] b, F x ∈ fiber x := by
      filter_upwards [Ioo_mem_nhdsLT hab] with x hx
      exact hFb.2 x hx
    have hE : E ∈ fiber b := hclosed b hab F E hlim hevent
    obtain ⟨c, F', hbc, _, hF', hF'eq⟩ := analyticBranch_extend_right hclusters hab hab hE hFb hlim
    have hc : c ∈ ends :=
      ⟨hle.trans hbc.le, F', hF', (hF'eq.mono (Ioo_subset_Ioo_right hle)).trans hFseed⟩
    exact (not_lt_of_ge (le_csSup hbdd hc)) hbc
  refine ⟨F, hFOn (J := Ioi a) ?_, hFseed⟩
  intro x hx
  obtain ⟨b, hb, hxb⟩ := not_bddAbove_iff.mp hunbounded x
  exact ⟨⟨b, hb⟩, hx, hxb⟩

/-- Feynman–Hellmann for an affine weak eigenvalue equation on a real form space.
For complex Hermitian forms this applies to their real parts. -/
theorem hasDerivAt_of_normalized_weak_eigenpair
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P Q N : X →L[ℝ] X →L[ℝ] ℝ)
    (hP : ∀ x y, P x y = P y x) (hQ : ∀ x y, Q x y = Q y x)
    (hN : ∀ x y, N x y = N y x) {u : ℝ → X} {u' : X} {energy : ℝ → ℝ} {s : ℝ}
    (hu : HasDerivAt u u' s)
    (hweak : ∀ᶠ t in 𝓝 s, ∀ v : X,
      P (u t) v + t * Q (u t) v = energy t * N (u t) v)
    (hnorm : ∀ᶠ t in 𝓝 s, N (u t) (u t) = 1) :
    HasDerivAt energy (Q (u s) (u s)) s := by
  have hpair (B : X →L[ℝ] X →L[ℝ] ℝ) :
      HasDerivAt (fun t => B (u t) (u t)) (B u' (u s) + B (u s) u') s :=
    (B.hasFDerivAt.comp_hasDerivAt s hu).clm_apply hu
  have hnormConst : HasDerivAt (fun t => N (u t) (u t)) 0 s :=
    (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hnorm
  have hnormDeriv : N u' (u s) + N (u s) u' = 0 :=
    (hpair N).unique hnormConst
  have hweakAt : ∀ v : X, P (u s) v + s * Q (u s) v = energy s * N (u s) v :=
    hweak.self_of_nhds
  have hweakLeft : P u' (u s) + s * Q u' (u s) = energy s * N u' (u s) := by
    rw [hP u' (u s), hQ u' (u s), hN u' (u s)]
    exact hweakAt u'
  have hcancel :
      P u' (u s) + P (u s) u' + (Q (u s) (u s) + s * (Q u' (u s) + Q (u s) u')) =
        Q (u s) (u s) := by
    calc
      _ = Q (u s) (u s) + ((P u' (u s) + s * Q u' (u s)) +
          (P (u s) u' + s * Q (u s) u')) := by ring
      _ = Q (u s) (u s) + energy s * (N u' (u s) + N (u s) u') := by
        rw [hweakLeft, hweakAt u', mul_add]
      _ = _ := by rw [hnormDeriv, mul_zero, add_zero]
  have henergy : HasDerivAt (fun t => P (u t) (u t) + t * Q (u t) (u t))
      (Q (u s) (u s)) s := by
    simpa only [id_eq, one_mul, hcancel] using
      (hpair P).fun_add ((hasDerivAt_id s).fun_mul (hpair Q))
  apply henergy.congr_of_eventuallyEq
  filter_upwards [hweak, hnorm] with t hEquation hUnit
  rw [hEquation (u t), hUnit, mul_one]

private theorem real_smul_eq_ofReal_smul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X] (r : ℝ) (x : X) :
    r • x = (r : ℂ) • x := by
  simpa using (smul_assoc r (1 : ℂ) x).symm

/-- The real part of a bounded complex sesquilinear form is a bounded real
bilinear form on the same space. -/
noncomputable def realPartSesquilinear {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X]
    (q : X →L⋆[ℂ] X →L[ℂ] ℂ) : X →L[ℝ] X →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v => (q u v).re)
    (fun u u' v => by simp)
    (fun r u v => by
      rw [real_smul_eq_ofReal_smul, map_smulₛₗ, smul_apply]
      simp [smul_eq_mul, Complex.mul_re])
    (fun u v v' => by simp)
    (fun r u v => by
      rw [real_smul_eq_ofReal_smul, map_smul]
      simp [smul_eq_mul, Complex.mul_re])).mkContinuous₂ ‖q‖ (by
    intro u v
    simpa only [LinearMap.mk₂_apply, Real.norm_eq_abs] using
      (Complex.abs_re_le_norm (q u v)).trans (q.le_opNorm₂ u v))

@[simp]
theorem realPartSesquilinear_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X]
    (q : X →L⋆[ℂ] X →L[ℂ] ℂ) (u v : X) :
    realPartSesquilinear q u v = (q u v).re := rfl

/-- Feynman–Hellmann in the complex Hermitian weak-form convention. -/
theorem hasDerivAt_of_normalized_hermitian_eigenpair
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X] (P Q N : X →L⋆[ℂ] X →L[ℂ] ℂ)
    (hP : ∀ x y, P x y = star (P y x)) (hQ : ∀ x y, Q x y = star (Q y x))
    (hN : ∀ x y, N x y = star (N y x)) {u : ℝ → X} {u' : X}
    {energy : ℝ → ℝ} {s : ℝ} (hu : HasDerivAt u u' s)
    (hweak : ∀ᶠ t in 𝓝 s, ∀ v : X,
      P v (u t) + (t : ℂ) * Q v (u t) = (energy t : ℂ) * N v (u t))
    (hnorm : ∀ᶠ t in 𝓝 s, (N (u t) (u t)).re = 1) :
    HasDerivAt energy (Q (u s) (u s)).re s := by
  have hsymm (q : X →L⋆[ℂ] X →L[ℂ] ℂ) (hq : ∀ x y, q x y = star (q y x))
      (x y : X) : realPartSesquilinear q x y = realPartSesquilinear q y x := by
    simp only [realPartSesquilinear_apply]
    exact (congrArg Complex.re (hq x y)).trans (Complex.conj_re _)
  have hRealWeak : ∀ᶠ t in 𝓝 s, ∀ v : X, realPartSesquilinear P (u t) v +
      t * realPartSesquilinear Q (u t) v = energy t * realPartSesquilinear N (u t) v := by
    filter_upwards [hweak] with t ht
    intro v
    rw [hsymm P hP (u t) v, hsymm Q hQ (u t) v, hsymm N hN (u t) v]
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re (ht v)
  simpa only [realPartSesquilinear_apply] using
    hasDerivAt_of_normalized_weak_eigenpair (realPartSesquilinear P)
    (realPartSesquilinear Q) (realPartSesquilinear N)
    (hsymm P hP) (hsymm Q hQ) (hsymm N hN) hu hRealWeak (by simpa using hnorm)

/-- Pull back the Hilbert space inner product along the embedding of the form space. -/
noncomputable def embeddedInnerForm {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : X →L[ℂ] H) :
    X →L⋆[ℂ] X →L[ℂ] ℂ :=
  ((ContinuousLinearMap.compL ℂ X H ℂ).flip J).comp ((innerSL ℂ).comp J)

@[simp]
theorem embeddedInnerForm_apply {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : X →L[ℂ] H) (u v : X) :
    embeddedInnerForm J u v = inner ℂ (J u) (J v) := rfl

/-- The derivative of a branch of an affine Hermitian weak fibre form, with
normalization in the target Hilbert space of the form embedding. -/
theorem hasDerivAt_of_normalized_embedded_eigenpair
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : X →L[ℂ] H) (P Q : X →L⋆[ℂ] X →L[ℂ] ℂ)
    (hP : ∀ x y, P x y = star (P y x)) (hQ : ∀ x y, Q x y = star (Q y x))
    {u : ℝ → X} {u' : X} {energy : ℝ → ℝ} {s : ℝ} (hu : HasDerivAt u u' s)
    (hweak : ∀ᶠ t in 𝓝 s, ∀ v : X,
      P v (u t) + (t : ℂ) * Q v (u t) = (energy t : ℂ) * inner ℂ (J v) (J (u t)))
    (hnorm : ∀ᶠ t in 𝓝 s, ‖J (u t)‖ = 1) :
    HasDerivAt energy (Q (u s) (u s)).re s := by
  have hN (x y : X) : embeddedInnerForm J x y = star (embeddedInnerForm J y x) := by
    simpa only [embeddedInnerForm_apply, starRingEnd_apply] using
      (inner_conj_symm (𝕜 := ℂ) (J x) (J y)).symm
  apply hasDerivAt_of_normalized_hermitian_eigenpair P Q (embeddedInnerForm J) hP hQ hN hu
  · simpa only [embeddedInnerForm_apply] using hweak
  · filter_upwards [hnorm] with t ht
    simp [inner_self_eq_norm_sq_to_K, ht]

/-- The first nonzero analytic factor of a germ in the kernel of a scalar
functional is still in that kernel. For a traceless matrix germ, take the
functional to be the trace. -/
theorem analytic_factor_in_kernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {f : ℝ → E} {a : ℝ} (hf : AnalyticAt ℝ f a)
    (hne : ¬ f =ᶠ[𝓝 a] 0) (hzero : ∀ᶠ t in 𝓝 a, L (f t) = 0) :
    ∃ (n : ℕ) (g : ℝ → E), AnalyticAt ℝ g a ∧ g a ≠ 0 ∧
      (f =ᶠ[𝓝 a] fun t => (t - a) ^ n • g t) ∧
      (∀ᶠ t in 𝓝 a, L (g t) = 0) := by
  have hord : analyticOrderAt f a ≠ ⊤ := fun h => hne (analyticOrderAt_eq_top.mp h)
  obtain ⟨g, hg, hg₀, heq⟩ := hf.analyticOrderAt_ne_top.mp hord
  refine ⟨analyticOrderNatAt f a, g, hg, hg₀, heq, ?_⟩
  have hga : AnalyticAt ℝ (fun t => L (g t)) a := (L.analyticAt _).comp hg
  apply hga.frequently_zero_iff_eventually_zero.mp
  have hpunctured : ∀ᶠ t in 𝓝[≠] a, t ≠ a := self_mem_nhdsWithin
  apply Filter.Eventually.frequently
  filter_upwards [heq.filter_mono nhdsWithin_le_nhds, hzero.filter_mono nhdsWithin_le_nhds,
    hpunctured] with t ht hLt hta
  rw [ht, map_smul, smul_eq_mul] at hLt
  exact (mul_eq_zero.mp hLt).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hta))

private theorem sqrt_analyticAt_pos {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have hExp (y : ℝ) : AnalyticAt ℝ Real.exp y := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_analytic y
  have hlog : AnalyticAt ℝ (fun y => Real.log y * (1 / 2 : ℝ)) x :=
    (analyticAt_log hx).mul analyticAt_const
  apply ((hExp _).comp hlog).congr
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  rfl

private noncomputable def complexInnerAsRealBilinear {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [InnerProductSpace ℂ H] [IsScalarTower ℝ ℂ H] :
    H →L[ℝ] H →L[ℝ] ℂ :=
  (LinearMap.mk₂ ℝ (inner ℂ)
    (fun x y z => inner_add_left x y z)
    (fun r x y => by
      rw [real_smul_eq_ofReal_smul]
      exact inner_smul_real_left (𝕜 := ℂ) x y r)
    (fun x y z => inner_add_right x y z)
    (fun r x y => by
      rw [real_smul_eq_ofReal_smul]
      exact inner_smul_real_right (𝕜 := ℂ) x y r)).mkContinuous₂ 1 (by
    intro x y
    simpa using (norm_inner_le_norm (𝕜 := ℂ) x y))

/-- Complex inner products of real-analytic curves are real-analytic. -/
theorem analyticAt_inner_along_real {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [InnerProductSpace ℂ H] [IsScalarTower ℝ ℂ H]
    {v w : ℝ → H} {a : ℝ} (hv : AnalyticAt ℝ v a) (hw : AnalyticAt ℝ w a) :
    AnalyticAt ℝ (fun t => inner ℂ (v t) (w t)) a :=
  ((complexInnerAsRealBilinear (H := H)).analyticAt_bilinear
    (v a, w a)).comp₂ hv hw

/-- Unit-normalization preserves real analyticity at a point where the vector is nonzero. -/
theorem analyticAt_normalize_along_real {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [InnerProductSpace ℂ H] [IsScalarTower ℝ ℂ H]
    {v : ℝ → H} {a : ℝ} (hv : AnalyticAt ℝ v a) (h₀ : v a ≠ 0) :
    AnalyticAt ℝ (fun t => NormedSpace.normalize (v t)) a := by
  have hNormSq : AnalyticAt ℝ (fun t => ‖v t‖ ^ 2) a := by
    have h : AnalyticAt ℝ (fun t => Complex.reCLM (inner ℂ (v t) (v t))) a :=
      (Complex.reCLM.analyticAt (inner ℂ (v a) (v a))).comp
      (f := fun t : ℝ => inner ℂ (v t) (v t)) (x := a)
      (analyticAt_inner_along_real hv hv)
    apply h.congr
    filter_upwards with t
    rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    change ((‖v t‖ : ℂ) ^ 2).re = (‖v t‖ ^ 2 : ℝ)
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hNorm₀ : ‖v a‖ ≠ 0 := norm_ne_zero_iff.mpr h₀
  have hNorm : AnalyticAt ℝ (fun t => ‖v t‖) a := by
    have h : AnalyticAt ℝ (Real.sqrt ∘ fun t => ‖v t‖ ^ 2) a :=
      (sqrt_analyticAt_pos (sq_pos_of_ne_zero hNorm₀)).comp
        (f := fun t : ℝ => ‖v t‖ ^ 2) (x := a) hNormSq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h
  exact (hNorm.inv hNorm₀).smul hv

/-- Local real-analytic Gram–Schmidt for a finite frame that is orthonormal at
the base parameter. The orthonormal frame agrees there and keeps the span of
the original frame on a neighborhood. -/
theorem analytic_orthonormal_frame {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [InnerProductSpace ℂ H] [IsScalarTower ℝ ℂ H]
    {n : ℕ} {s : ℝ} (v : Fin n → ℝ → H) (hv : ∀ i, AnalyticAt ℝ (v i) s)
    (h₀ : Orthonormal ℂ (fun i => v i s)) :
    ∃ w : Fin n → ℝ → H, (∀ i, AnalyticAt ℝ (w i) s) ∧ (∀ i, w i s = v i s) ∧
      ∀ᶠ t in 𝓝 s, Orthonormal ℂ (fun i => w i t) ∧
        Submodule.span ℂ (range (fun i => w i t)) = Submodule.span ℂ (range (fun i => v i t)) := by
  classical
  induction n with
  | zero =>
    refine ⟨v, hv, fun _ => rfl, Filter.Eventually.of_forall (fun _ => ⟨?_, rfl⟩)⟩
    exact orthonormal_iff_ite.mpr fun i => Fin.elim0 i
  | succ n ih =>
    obtain ⟨e, he, he₀, heLocal⟩ := ih (fun i => v i.succ)
      (fun i => hv i.succ) (h₀.comp Fin.succ (Fin.succ_injective _))
    let proj (t : ℝ) := ∑ i : Fin n, inner ℂ (e i t) (v 0 t) • e i t
    have hProj : AnalyticAt ℝ proj s :=
      Finset.univ.analyticAt_fun_sum fun i _ =>
        (analyticAt_inner_along_real (he i) (hv 0)).smul (he i)
    have hProj₀ : proj s = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [he₀, h₀.inner_eq_zero (Fin.succ_ne_zero i), zero_smul]
    let r (t : ℝ) := v 0 t - proj t
    have hr : AnalyticAt ℝ r s := (hv 0).sub hProj
    have hr₀ : r s = v 0 s := by simp [r, hProj₀]
    have hrNorm : ‖r s‖ = 1 := by rw [hr₀]; exact h₀.norm_eq_one 0
    have hrNe : r s ≠ 0 := by
      intro heq
      rw [heq, norm_zero] at hrNorm
      exact zero_ne_one hrNorm
    let head (t : ℝ) := NormedSpace.normalize (r t)
    have hHead : AnalyticAt ℝ head s := analyticAt_normalize_along_real hr hrNe
    have hHead₀ : head s = v 0 s :=
      (NormedSpace.normalize_eq_self_of_norm_eq_one hrNorm).trans hr₀
    let w (i : Fin (n + 1)) (t : ℝ) := Matrix.vecCons (head t) (fun j => e j t) i
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [w, Matrix.cons_val_zero] using hHead
      · simpa only [w, Matrix.cons_val_succ] using he j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [w, Matrix.cons_val_zero] using hHead₀
      · simpa only [w, Matrix.cons_val_succ] using he₀ j
    filter_upwards [heLocal, hr.continuousAt.eventually_ne hrNe] with t hlocal hrNe_t
    obtain ⟨horth, hspan⟩ := hlocal
    constructor
    · apply orthonormal_vecCons_iff.mpr
      refine ⟨NormedSpace.norm_normalize hrNe_t, ?_, horth⟩
      intro i
      have horthR : inner ℂ (e i t) (r t) = 0 := by
        dsimp only [r, proj]
        rw [inner_sub_right, horth.inner_right_fintype, sub_self]
      have hright : inner ℂ (e i t) (head t) = 0 := by
        simp only [head, NormedSpace.normalize, real_smul_eq_ofReal_smul, inner_smul_right,
          horthR, mul_zero]
      rw [← inner_conj_symm, hright, map_zero]
    · let V := Submodule.span ℂ (range (fun i => v i t))
      let W := Submodule.span ℂ (range (fun i => w i t))
      change W = V
      have hEInV (i : Fin n) : e i t ∈ V := by
        have hi : e i t ∈ Submodule.span ℂ (range fun j => e j t) :=
          Submodule.subset_span ⟨i, rfl⟩
        rw [hspan] at hi
        apply Submodule.span_mono _ hi
        rintro _ ⟨j, rfl⟩
        exact ⟨j.succ, rfl⟩
      have hHeadInV : head t ∈ V := by
        have hProjInV : proj t ∈ V :=
          V.sum_mem fun i _ => V.smul_mem _ (hEInV i)
        have rInV : r t ∈ V := V.sub_mem (Submodule.subset_span ⟨0, rfl⟩) hProjInV
        dsimp only [head]
        rw [NormedSpace.normalize, real_smul_eq_ofReal_smul]
        exact V.smul_mem _ rInV
      have hEInW (i : Fin n) : e i t ∈ W :=
        Submodule.subset_span ⟨i.succ, by simp [w]⟩
      have hZeroInW : v 0 t ∈ W := by
        have hHeadInW : head t ∈ W := Submodule.subset_span ⟨0, by simp [w]⟩
        have hrInW : r t ∈ W := by
          have hsmul := W.smul_mem (‖r t‖ : ℂ) hHeadInW
          rw [← real_smul_eq_ofReal_smul] at hsmul
          dsimp only [head] at hsmul
          rw [NormedSpace.norm_smul_normalize] at hsmul
          exact hsmul
        have hProjInW : proj t ∈ W :=
          W.sum_mem fun i _ => W.smul_mem _ (hEInW i)
        simpa [r] using W.add_mem hrInW hProjInW
      have hTailW : Submodule.span ℂ (range fun i : Fin n => e i t) ≤ W := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact hEInW i
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨i, rfl⟩
        change w i t ∈ V
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [w, Matrix.cons_val_zero] using hHeadInV
        · simpa only [w, Matrix.cons_val_succ] using hEInV j
      · rintro _ ⟨i, rfl⟩
        change v i t ∈ W
        refine Fin.cases hZeroInW (fun j => ?_) i
        have hj : v j.succ t ∈ Submodule.span ℂ (range fun i : Fin n => v i.succ t) :=
          Submodule.subset_span ⟨j, rfl⟩
        rw [← hspan] at hj
        exact hTailW hj

/-- A finite sum of squares of real-analytic scalar germs admits a signed
analytic square root, including at a common zero. -/
theorem analyticAt_exists_signed_sqrt_sum_sq {ι : Type*} [Fintype ι]
    {f : ℝ → ι → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f a) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g a ∧
      ∀ᶠ t in 𝓝 a, (g t) ^ 2 = ∑ i : ι, (f t i) ^ 2 := by
  classical
  by_cases hzero : f =ᶠ[𝓝 a] 0
  · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [hzero] with t ht
    simp [ht]
  · have hord : analyticOrderAt f a ≠ ⊤ := fun h => hzero (analyticOrderAt_eq_top.mp h)
    let n := analyticOrderNatAt f a
    obtain ⟨v, hv, hva, hfactor⟩ := hf.analyticOrderAt_ne_top.mp hord
    let s (t : ℝ) := ∑ i : ι, (v t i) ^ 2
    have hs : AnalyticAt ℝ s a := by
      apply Finset.univ.analyticAt_fun_sum
      intro i _
      exact ((analyticAt_pi_iff (f := fun i t => v t i)).1 hv i).pow 2
    have hpos : 0 < s a := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hva
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    let g (t : ℝ) := (t - a) ^ n * Real.sqrt (s t)
    have hpoly : AnalyticAt ℝ (fun t : ℝ => (t - a) ^ n) a :=
      (analyticAt_id.sub analyticAt_const).pow n
    refine ⟨g, hpoly.mul ((sqrt_analyticAt_pos hpos).comp hs), ?_⟩
    filter_upwards [hfactor] with t ht
    have hnonneg : 0 ≤ s t := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simp only [g, n, mul_pow, Real.sq_sqrt hnonneg, ht, Pi.smul_apply, smul_eq_mul, s,
      Finset.mul_sum]

/-- Local analytic roots of the characteristic equation of a two-by-two
Hermitian matrix. Here the diagonal entries are a,b and the off-diagonal
entry has real and imaginary parts c,d. -/
theorem twoByTwo_analytic_characteristic_roots
    {a b c d : ℝ → ℝ} {s : ℝ}
    (ha : AnalyticAt ℝ a s) (hb : AnalyticAt ℝ b s)
    (hc : AnalyticAt ℝ c s) (hd : AnalyticAt ℝ d s) :
    ∃ p q : ℝ → ℝ, AnalyticAt ℝ p s ∧ AnalyticAt ℝ q s ∧
      ∀ᶠ t in 𝓝 s, ∀ E : ℝ,
        (E - a t) * (E - b t) - ((c t)^2 + (d t)^2) = 0 ↔ E = p t ∨ E = q t := by
  let v (t : ℝ) : Fin 3 → ℝ :=
    fun i => if i = 0 then a t - b t else if i = 1 then 2 * c t else 2 * d t
  have hv : AnalyticAt ℝ v s := by
    apply (analyticAt_pi_iff (f := fun i t => v t i)).2
    intro i
    fin_cases i
    · have huv : AnalyticAt ℝ (fun t => a t - b t) s := ha.sub hb
      simpa [v] using huv
    · have huv : AnalyticAt ℝ (fun t => 2 * c t) s :=
        (analyticAt_const (v := (2 : ℝ))).mul hc
      simpa [v] using huv
    · have huv : AnalyticAt ℝ (fun t => 2 * d t) s :=
        (analyticAt_const (v := (2 : ℝ))).mul hd
      simpa [v] using huv
  obtain ⟨g, hg, hsq⟩ := analyticAt_exists_signed_sqrt_sum_sq hv
  let p (t : ℝ) := (a t + b t + g t) / 2
  let q (t : ℝ) := (a t + b t - g t) / 2
  refine ⟨p, q, ((ha.add hb).add hg).div analyticAt_const two_ne_zero,
    ((ha.add hb).sub hg).div analyticAt_const two_ne_zero, ?_⟩
  filter_upwards [hsq] with t ht E
  have hdisc : (g t)^2 = (a t - b t)^2 + (2 * c t)^2 + (2 * d t)^2 := by
    simpa [v, Fin.sum_univ_three] using ht
  have hchar :
      (E - a t) * (E - b t) - ((c t)^2 + (d t)^2) = (E - p t) * (E - q t) := by
    calc
      _ = ((2 * E - a t - b t)^2 - ((a t - b t)^2 + (2 * c t)^2 + (2 * d t)^2)) / 4 := by ring
      _ = ((2 * E - a t - b t)^2 - (g t)^2) / 4 := by rw [hdisc]
      _ = _ := by dsimp [p, q]; ring
  rw [hchar, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The two real diagonal entries and one complex off-diagonal entry
of a two-by-two Hermitian matrix. -/
noncomputable def twoByTwoHermitian (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), (c : ℂ) + (d : ℂ) * Complex.I;
    (c : ℂ) - (d : ℂ) * Complex.I, (b : ℂ)]

theorem twoByTwoHermitian_hasEigenvalue_iff (a b c d E : ℝ) :
    Module.End.HasEigenvalue (twoByTwoHermitian a b c d).toLin' (E : ℂ) ↔
      (E - a) * (E - b) - (c ^ 2 + d ^ 2) = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    Matrix.charpoly_fin_two, Polynomial.IsRoot]
  have hEval : ((Polynomial.X ^ 2 - Polynomial.C (twoByTwoHermitian a b c d).trace *
      Polynomial.X + Polynomial.C (twoByTwoHermitian a b c d).det).eval (E : ℂ)) =
      (((E - a) * (E - b) - (c ^ 2 + d ^ 2) : ℝ) : ℂ) := by
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, twoByTwoHermitian, Matrix.trace_fin_two_of,
      Matrix.det_fin_two_of, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow]
    calc
      _ = ((E : ℂ) - (a : ℂ)) * ((E : ℂ) - (b : ℂ)) -
          ((c : ℂ) ^ 2 - (d : ℂ) ^ 2 * Complex.I ^ 2) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hEval, Complex.ofReal_eq_zero]

/-- Real eigenvalues of an analytic two-by-two Hermitian family admit two
analytic labels on a neighborhood of any parameter, including collisions. -/
theorem twoByTwo_analytic_eigenvalues
    {a b c d : ℝ → ℝ} {s : ℝ}
    (ha : AnalyticAt ℝ a s) (hb : AnalyticAt ℝ b s)
    (hc : AnalyticAt ℝ c s) (hd : AnalyticAt ℝ d s) :
    ∃ p q : ℝ → ℝ, AnalyticAt ℝ p s ∧ AnalyticAt ℝ q s ∧
      ∀ᶠ t in 𝓝 s, ∀ E : ℝ,
        Module.End.HasEigenvalue (twoByTwoHermitian (a t) (b t) (c t) (d t)).toLin' (E : ℂ) ↔
          E = p t ∨ E = q t := by
  obtain ⟨p, q, hp, hq, hroots⟩ := twoByTwo_analytic_characteristic_roots ha hb hc hd
  refine ⟨p, q, hp, hq, ?_⟩
  filter_upwards [hroots] with t ht E
  exact (twoByTwoHermitian_hasEigenvalue_iff _ _ _ _ E).trans (ht E)

/-- Two projections at distance less than one restrict injectively into
each other's ranges. This is the operator-norm step in cluster-rank stability. -/
theorem projection_injective_on_range_of_norm_sub_lt_one
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (P Q : X →L[𝕜] X) (hP : ∀ x, P (P x) = P x) (hPQ : ‖P - Q‖ < 1) :
    Function.Injective (fun x : LinearMap.range P.toLinearMap => Q (x : X)) := by
  intro x y hxy
  have hfix (z : LinearMap.range P.toLinearMap) : P (z : X) = (z : X) := by
    obtain ⟨w, hw⟩ := z.prop
    have hw' : P w = (z : X) := hw
    rw [← hw', hP]
  have hdelta : (P - Q) ((x : X) - (y : X)) = (x : X) - (y : X) := by
    simp [map_sub, hfix, hxy]
  apply Subtype.ext
  by_contra hne
  have hpos : 0 < ‖(x : X) - (y : X)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hle : ‖(x : X) - (y : X)‖ ≤ ‖P - Q‖ * ‖(x : X) - (y : X)‖ := by
    calc
      _ = ‖(P - Q) ((x : X) - (y : X))‖ := by rw [hdelta]
      _ ≤ _ := (P - Q).le_opNorm _
  exact (not_lt_of_ge hle) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hPQ hpos)

/-- A norm-continuous family of projections has locally constant finite rank. -/
theorem projection_ranges_finrank_eq_of_norm_sub_lt_one
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (P Q : X →L[𝕜] X) (hP : ∀ x, P (P x) = P x) (hQ : ∀ x, Q (Q x) = Q x)
    (hPQ : ‖P - Q‖ < 1) [FiniteDimensional 𝕜 (LinearMap.range P.toLinearMap)] :
    Module.finrank 𝕜 (LinearMap.range P.toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range Q.toLinearMap) := by
  let f : LinearMap.range P.toLinearMap →ₗ[𝕜] LinearMap.range Q.toLinearMap :=
    LinearMap.codRestrict _ (Q.toLinearMap.comp (LinearMap.range P.toLinearMap).subtype)
      (fun x => ⟨x, rfl⟩)
  let g : LinearMap.range Q.toLinearMap →ₗ[𝕜] LinearMap.range P.toLinearMap :=
    LinearMap.codRestrict _ (P.toLinearMap.comp (LinearMap.range Q.toLinearMap).subtype)
      (fun x => ⟨x, rfl⟩)
  have hf : Function.Injective f := fun _ _ heq =>
    projection_injective_on_range_of_norm_sub_lt_one P Q hP hPQ (congrArg Subtype.val heq)
  have hQP : ‖Q - P‖ < 1 := by simpa only [norm_sub_rev] using hPQ
  have hg : Function.Injective g := fun _ _ heq =>
    projection_injective_on_range_of_norm_sub_lt_one Q P hQ hQP (congrArg Subtype.val heq)
  let _ : FiniteDimensional 𝕜 (LinearMap.range Q.toLinearMap) := FiniteDimensional.of_injective g hg
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
    (LinearMap.finrank_le_finrank_of_injective hg)

/-- Transport an orthonormal basis of the range of a projection along a
real-analytic family of projections. -/
theorem analytic_orthonormal_frame_of_projections
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {s : ℝ}
    (hP : AnalyticAt ℝ P s)
    (hproj : ∀ᶠ t in 𝓝 s, ∀ x, P t (P t x) = P t x)
    [FiniteDimensional ℂ (LinearMap.range (P s).toLinearMap)]
    {n : ℕ} (v : Fin n → H) (hv : Orthonormal ℂ v)
    (hspan : Submodule.span ℂ (range v) = LinearMap.range (P s).toLinearMap) :
    ∃ w : Fin n → ℝ → H, (∀ i, AnalyticAt ℝ (w i) s) ∧ (∀ i, w i s = v i) ∧
      ∀ᶠ t in 𝓝 s, Orthonormal ℂ (fun i => w i t) ∧
        Submodule.span ℂ (range (fun i => w i t)) = LinearMap.range (P t).toLinearMap := by
  let u (i : Fin n) (t : ℝ) := P t (v i)
  have hu (i) : AnalyticAt ℝ (u i) s :=
    (((ContinuousLinearMap.apply ℂ H (v i)).restrictScalars ℝ).analyticAt (P s)).comp
      (f := P) (x := s) hP
  have hproj₀ := hproj.self_of_nhds
  have hu₀ (i) : u i s = v i := by
    have hi : v i ∈ LinearMap.range (P s).toLinearMap :=
      hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := hi
    change P s x = v i at hx
    show P s (v i) = v i
    rw [← hx, hproj₀]
  obtain ⟨w, hw, hw₀, hLocal⟩ := analytic_orthonormal_frame u hu (by
    simpa only [hu₀] using hv)
  refine ⟨w, hw, fun i => (hw₀ i).trans (hu₀ i), ?_⟩
  have hNear : ∀ᶠ t in 𝓝 s, ‖P t - P s‖ < 1 := by
    have hc : ContinuousAt (fun t => ‖P t - P s‖) s :=
      (hP.continuousAt.sub continuousAt_const).norm
    exact hc.eventually_lt continuousAt_const (by simp)
  filter_upwards [hLocal, hproj, hNear] with t ht htProj htNear
  let f : LinearMap.range (P t).toLinearMap →ₗ[ℂ] LinearMap.range (P s).toLinearMap :=
    LinearMap.codRestrict _ ((P s).toLinearMap.comp (LinearMap.range (P t).toLinearMap).subtype)
      (fun x => ⟨x, rfl⟩)
  have hf : Function.Injective f := fun _ _ heq =>
    projection_injective_on_range_of_norm_sub_lt_one (P t) (P s) htProj htNear
      (congrArg Subtype.val heq)
  let _ : FiniteDimensional ℂ (LinearMap.range (P t).toLinearMap) :=
    FiniteDimensional.of_injective f hf
  refine ⟨ht.1, Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · rw [ht.2]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  · have hEq := projection_ranges_finrank_eq_of_norm_sub_lt_one
      (P s) (P t) hproj₀ htProj (by simpa only [norm_sub_rev] using htNear)
    rw [← hEq, ← hspan, finrank_span_eq_card hv.linearIndependent,
      finrank_span_eq_card ht.1.linearIndependent]

/-- A finite orthonormal frame gives an isometric embedding of its fixed
coordinate space. The embedding is real analytic when the frame is. -/
theorem analytic_isometry_of_orthonormal_frame
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E) {w : Fin n → ℝ → H} {s : ℝ}
    (hw : ∀ i, AnalyticAt ℝ (w i) s)
    (horth : ∀ᶠ t in 𝓝 s, Orthonormal ℂ (fun i => w i t)) :
    ∃ U : ℝ → E →L[ℂ] H, AnalyticAt ℝ U s ∧ (∀ t i, U t (b i) = w i t) ∧
      ∀ᶠ t in 𝓝 s,
        (∀ x y, inner ℂ (U t x) (U t y) = inner ℂ x y) ∧
        LinearMap.range (U t).toLinearMap = Submodule.span ℂ (range fun i => w i t) := by
  let U (t : ℝ) : E →L[ℂ] H := ∑ i, InnerProductSpace.rankOne ℂ (w i t) (b i)
  have hU₀ (t : ℝ) (x : E) : U t x = ∑ i, inner ℂ (b i) x • w i t := by simp [U]
  have hUB (t : ℝ) (i : Fin n) : U t (b i) = w i t := by
    classical
    rw [hU₀]
    simp [orthonormal_iff_ite.mp b.orthonormal, ite_smul, eq_comm]
  have hU : AnalyticAt ℝ U s := by
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    let L : H →L[ℝ] E →L[ℂ] H :=
      ((ContinuousLinearMap.smulRightL ℂ E H (innerSL ℂ (b i))).restrictScalars ℝ)
    exact (L.analyticAt (w i s)).comp (f := w i) (x := s) (hw i)
  refine ⟨U, hU, hUB, ?_⟩
  filter_upwards [horth] with t ht
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · intro x y
    rw [hU₀, hU₀, ht.inner_sum, ← b.orthonormal.inner_sum,
      b.sum_repr', b.sum_repr']
  · rintro _ ⟨x, rfl⟩
    show U t x ∈ Submodule.span ℂ (range fun i => w i t)
    rw [hU₀]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, hUB t i⟩

/-- Analytic identifications of moving projection ranges with the range at
the base parameter. -/
theorem analytic_isometry_onto_projection_range
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {s : ℝ} (hP : AnalyticAt ℝ P s)
    (hproj : ∀ᶠ t in 𝓝 s, ∀ x, P t (P t x) = P t x)
    [FiniteDimensional ℂ (LinearMap.range (P s).toLinearMap)] :
    ∃ U : ℝ → (LinearMap.range (P s).toLinearMap) →L[ℂ] H,
      AnalyticAt ℝ U s ∧
        ∀ᶠ t in 𝓝 s,
          (∀ x y, inner ℂ (U t x) (U t y) = inner ℂ x y) ∧
          LinearMap.range (U t).toLinearMap = LinearMap.range (P t).toLinearMap := by
  let E := LinearMap.range (P s).toLinearMap
  let b := stdOrthonormalBasis ℂ E
  let v (i : Fin (Module.finrank ℂ E)) : H := b i
  have hv : Orthonormal ℂ v :=
    orthonormal_iff_ite.mpr (orthonormal_iff_ite.mp b.orthonormal)
  have hspan : Submodule.span ℂ (range v) = E := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact (b i).property
    · intro x hx
      let y : E := ⟨x, hx⟩
      have heq := congrArg (fun z : E => (z : H)) (b.sum_repr' y)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at heq
      change (y : H) ∈ Submodule.span ℂ (range v)
      rw [← heq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨w, hw, _, hFrame⟩ := analytic_orthonormal_frame_of_projections hP hproj v hv hspan
  obtain ⟨U, hU, _, hURange⟩ := analytic_isometry_of_orthonormal_frame b hw
    (hFrame.mono fun _ h => h.1)
  refine ⟨U, hU, ?_⟩
  filter_upwards [hURange, hFrame] with t hU_t hw_t
  exact ⟨hU_t.1, hU_t.2.trans hw_t.2⟩

/-- Composition of real-analytic curves of complex-linear operators. -/
theorem analyticAt_clm_comp_along_real {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {A : ℝ → F →L[ℂ] G} {B : ℝ → E →L[ℂ] F} {s : ℝ}
    (hA : AnalyticAt ℝ A s) (hB : AnalyticAt ℝ B s) :
    AnalyticAt ℝ (fun t => (A t).comp (B t)) s := by
  let comp : (F →L[ℂ] G) →L[ℝ] (E →L[ℂ] F) →L[ℝ] (E →L[ℂ] G) :=
    (ContinuousLinearMap.compL ℂ E F G).bilinearRestrictScalars ℝ
  exact (comp.analyticAt_bilinear (A s, B s)).comp₂ hA hB

/-- Evaluation of a real-analytic operator on a real-analytic vector. -/
theorem analyticAt_clm_apply_along_real {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : ℝ → E →L[ℂ] F} {v : ℝ → E} {s : ℝ}
    (hA : AnalyticAt ℝ A s) (hv : AnalyticAt ℝ v s) :
    AnalyticAt ℝ (fun t => A t (v t)) s := by
  let ev : E →L[ℝ] (E →L[ℂ] F) →L[ℝ] F :=
    (ContinuousLinearMap.apply ℂ F).bilinearRestrictScalars ℝ
  exact (ev.analyticAt_bilinear (v s, A s)).comp₂ hv hA

private noncomputable def complexAdjointAsRealLinear
    (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] :
    (E →L[ℂ] F) →L[ℝ] (F →L[ℂ] E) :=
  ({ toFun := fun T => T.adjoint
     map_add' := fun A B => map_add ContinuousLinearMap.adjoint A B
     map_smul' := fun r A => by
       rw [real_smul_eq_ofReal_smul, map_smulₛₗ, Complex.conj_ofReal, ← real_smul_eq_ofReal_smul]
       rfl } : (E →L[ℂ] F) →ₗ[ℝ] (F →L[ℂ] E)).mkContinuous 1 (by
     intro A
     change ‖A.adjoint‖ ≤ 1 * ‖A‖
     simpa only [one_mul] using le_of_eq (ContinuousLinearMap.adjoint.norm_map A))

/-- The adjoint preserves real analyticity for complex-linear operators. -/
theorem analyticAt_clm_adjoint_along_real {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A : ℝ → E →L[ℂ] F} {s : ℝ} (hA : AnalyticAt ℝ A s) :
    AnalyticAt ℝ (fun t => (A t).adjoint) s :=
  ((complexAdjointAsRealLinear E F).analyticAt (A s)).comp (f := A) (x := s) hA

/-- Compress an analytic operator to the spaces parametrized by an analytic
family of identifications. -/
theorem analyticAt_clm_compression {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : ℝ → H →L[ℂ] H} {U : ℝ → E →L[ℂ] H} {s : ℝ}
    (hA : AnalyticAt ℝ A s) (hU : AnalyticAt ℝ U s) :
    AnalyticAt ℝ (fun t => (U t).adjoint.comp ((A t).comp (U t))) s :=
  analyticAt_clm_comp_along_real (analyticAt_clm_adjoint_along_real hU)
    (analyticAt_clm_comp_along_real hA hU)

/-- On an invariant range, the compression of an operator by an isometric
embedding intertwines with the original operator. -/
theorem clm_compression_intertwines {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (U : E →L[ℂ] H)
    (hU : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y)
    (hInv : ∀ x ∈ LinearMap.range U.toLinearMap, A x ∈ LinearMap.range U.toLinearMap) (x : E) :
    U ((U.adjoint.comp (A.comp U)) x) = A (U x) := by
  have hLeft (z : E) : U.adjoint (U z) = z := by
    apply ext_inner_right ℂ
    intro y
    rw [U.adjoint_inner_left, hU]
  change U (U.adjoint (A (U x))) = A (U x)
  obtain ⟨z, hz⟩ := hInv (U x) ⟨x, rfl⟩
  change U z = A (U x) at hz
  rw [← hz, hLeft]

/-- Represent an analytic operator on a moving invariant finite-dimensional
range by an analytic operator on the single range at the base parameter. -/
theorem analytic_compression_onto_projection_range
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P A : ℝ → H →L[ℂ] H} {s : ℝ} (hP : AnalyticAt ℝ P s) (hA : AnalyticAt ℝ A s)
    (hproj : ∀ᶠ t in 𝓝 s, ∀ x, P t (P t x) = P t x)
    (hcomm : ∀ᶠ t in 𝓝 s, ∀ x, A t (P t x) = P t (A t x))
    [FiniteDimensional ℂ (LinearMap.range (P s).toLinearMap)] :
    let E := LinearMap.range (P s).toLinearMap
    ∃ (U : ℝ → E →L[ℂ] H) (B : ℝ → E →L[ℂ] E),
      AnalyticAt ℝ U s ∧ AnalyticAt ℝ B s ∧
        ∀ᶠ t in 𝓝 s,
          (∀ x y, inner ℂ (U t x) (U t y) = inner ℂ x y) ∧
          LinearMap.range (U t).toLinearMap = LinearMap.range (P t).toLinearMap ∧
          (∀ x, U t (B t x) = A t (U t x)) ∧
          (IsSelfAdjoint (A t) → IsSelfAdjoint (B t)) := by
  dsimp only
  obtain ⟨U, hU, hURange⟩ := analytic_isometry_onto_projection_range hP hproj
  let B (t : ℝ) := (U t).adjoint.comp ((A t).comp (U t))
  refine ⟨U, B, hU, analyticAt_clm_compression hA hU, ?_⟩
  filter_upwards [hURange, hcomm] with t ht hc
  refine ⟨ht.1, ht.2, clm_compression_intertwines (A t) (U t) ht.1 ?_, ?_⟩
  · rw [ht.2]
    rintro _ ⟨x, rfl⟩
    exact ⟨A t x, (hc x).symm⟩
  · intro hAsymm
    simpa only [B, ContinuousLinearMap.comp_assoc] using hAsymm.adjoint_conj (U t)

/-- A finite-dimensional projection other than the identity has proper range. -/
theorem finrank_projection_range_lt_of_ne_one
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    (P : H →L[ℂ] H) (hP : ∀ x, P (P x) = P x) (hne : P ≠ 1) :
    Module.finrank ℂ (LinearMap.range P.toLinearMap) < Module.finrank ℂ H := by
  have hproper : LinearMap.range P.toLinearMap < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro htop
    apply hne
    ext x
    have hx : x ∈ LinearMap.range P.toLinearMap := htop ▸ Submodule.mem_top
    obtain ⟨y, hy⟩ := hx
    change P y = x at hy
    change P x = x
    rw [← hy, hP]
  simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt hproper

/-- The complement of a projection is a projection. -/
theorem complement_projection_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P : H →L[ℂ] H) (hP : ∀ x, P (P x) = P x) (x : H) :
    (1 - P) ((1 - P) x) = (1 - P) x := by
  change x - P x - P (x - P x) = x - P x
  rw [map_sub, hP, sub_self, sub_zero]

/-- The ranges of a self-adjoint projection and its complement are orthogonal. -/
theorem projection_complement_inner_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (hP : ∀ x, P (P x) = P x) (hsa : IsSelfAdjoint P)
    {x y : H} (hx : x ∈ LinearMap.range P.toLinearMap)
    (hy : y ∈ LinearMap.range (1 - P).toLinearMap) :
    inner ℂ x y = 0 := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  change P u = x at hu
  change v - P v = y at hv
  rw [← hu, ← hv, ← P.adjoint_inner_right, hsa.adjoint_eq, map_sub, hP, sub_self,
    inner_zero_right]

/-- The ranges of a projection and its complement together span the space. -/
theorem projection_range_sup_complement_eq_top {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (P : H →L[ℂ] H) :
    LinearMap.range P.toLinearMap ⊔ LinearMap.range (1 - P).toLinearMap = ⊤ := by
  apply top_unique
  intro x _
  exact Submodule.mem_sup.mpr ⟨P x, ⟨x, rfl⟩, (1 - P) x, ⟨x, rfl⟩, by simp⟩

end FlatBands
