import PeriodicAcoustic.AnalyticCollisionCounting
import PeriodicAcoustic.FinitePhaseResultant
import PeriodicAcoustic.HolomorphicCollisionResultant

/-! The finite Riesz panel part of Class 201. The reference branches need
only fail persistence at a comparison phase that may depend on the branch. -/

noncomputable section

open Set Filter Polynomial
open scoped BigOperators ENat Topology ComplexConjugate

namespace PeriodicAcoustic

/-- A finite list of analytic reference branches with no persistent common
branch has no common root in a deleted neighborhood. The permitted slope
sets may be different at every comparison phase. -/
theorem eventually_no_panel_root_of_branch_slopes {ι : Type*}
    {n : ℕ} {s : ℝ} (j₀ : ι) (P : ℝ → ι → ℂ[X])
    (branch : Fin n → ℝ → ℂ) (slope : Fin n → ℝ) (allowed : ι → Set ℝ)
    (hcover : ∀ᶠ t in 𝓝 s, ∀ w, (P t j₀).IsRoot w → ∃ i, w = branch i t)
    (hanalytic : ∀ i j, AnalyticAt ℝ (fun t => (P t j).eval (branch i t)) s)
    (hlimit : ∀ i j, (∀ᶠ t in 𝓝 s, (P t j).IsRoot (branch i t)) → slope i ∈ allowed j)
    (hsep : ∀ r : ℝ, ∃ j, r ∉ allowed j) :
    (∀ᶠ t in 𝓝[≠] s, ¬ ∃ w, ∀ j, (P t j).IsRoot w) ∧
      ¬ ∀ᶠ t in 𝓝 s, ∃ w, ∀ j, (P t j).IsRoot w := by
  classical
  choose j hj using fun i : Fin n => hsep (slope i)
  have habsent (i : Fin n) : ∀ᶠ t in 𝓝[≠] s, ¬ (P t (j i)).IsRoot (branch i t) := by
    rw [← not_frequently]
    intro hf
    exact hj i (hlimit i (j i) ((hanalytic i (j i)).frequently_zero_iff_eventually_zero.mp hf))
  have hfinite (T : Finset (Fin n)) :
      ∀ᶠ t in 𝓝[≠] s, ∀ i ∈ T, ¬ (P t (j i)).IsRoot (branch i t) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      filter_upwards [habsent i, ih] with t ht hrest k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact ht
      · exact hrest k hk'
  have hnon : ∀ᶠ t in 𝓝[≠] s, ¬ ∃ w, ∀ j, (P t j).IsRoot w := by
    filter_upwards [hcover.filter_mono nhdsWithin_le_nhds, hfinite Finset.univ] with t ht hnone
    rintro ⟨w, hw⟩
    obtain ⟨i, rfl⟩ := ht w (hw j₀)
    exact hnone i (Finset.mem_univ i) (hw (j i))
  refine ⟨hnon,?_⟩
  intro hall
  obtain ⟨t, ht, hn⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and hnon).exists
  exact hn ht

variable {ι : Type*} [Fintype ι]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem analyticAt_panel_charpoly_coeff {n : ℕ} (M : Z → Matrix (Fin n) (Fin n) ℂ)
    {z : Z} (hM : ∀ i j, AnalyticAt ℝ (fun t => M t i j) z) (l : ℕ) :
    AnalyticAt ℝ (fun t => (M t).charpoly.coeff l) z := by
  classical
  by_cases h : l ≤ n
  · have hf (t : Z) := (M t).charpoly_coeff_eq_sum_minors (n-l) (by simp)
    simp only [Fintype.card_fin, Nat.sub_sub_self h] at hf
    simp_rw [hf]
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_sum
    intro s _
    exact analyticOnNhd_det (U := {z}) (fun t => (M t).submatrix (Subtype.val : s → Fin n)
      Subtype.val) (fun i j y hy => (mem_singleton_iff.mp hy) ▸ hM i j) z (mem_singleton z)
  · have hf (t : Z) : (M t).charpoly.coeff l = 0 :=
      coeff_eq_zero_of_natDegree_lt (by simpa [(M t).charpoly_natDegree_eq_dim] using Nat.lt_of_not_ge h)
    simp_rw [hf]
    exact analyticAt_const

/-- Fixed formal degrees keep the joint determinant analytic as the leading
coefficient of the sum-of-squares polynomial changes. -/
theorem analyticAt_panel_resultant {d : ι → ℕ} (j₀ : ι)
    (M : (j : ι) → Z → Matrix (Fin (d j)) (Fin (d j)) ℂ)
    {z : Z} (hM : ∀ j i k, AnalyticAt ℝ (fun t => M j t i k) z) (D : ℕ) :
    AnalyticAt ℝ (fun t => (M j₀ t).charpoly.resultant
      (panelSumSquares (fun j => (M j t).charpoly)) (d j₀) D) z := by
  have hP (j : ι) (k : ℕ) : AnalyticAt ℝ (fun t => (M j t).charpoly.coeff k) z :=
    analyticAt_panel_charpoly_coeff (M j) (hM j) k
  have hQ (k : ℕ) : AnalyticAt ℝ
      (fun t => (panelSumSquares (fun j => (M j t).charpoly)).coeff k) z := by
    classical
    simp only [panelSumSquares, finsetSum_coeff, coeff_mul, coeff_map]
    apply Finset.analyticAt_fun_sum
    intro j _
    apply Finset.analyticAt_fun_sum
    intro l _
    exact (hP j l.1).mul ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hP j l.2))
  apply analyticOnNhd_det (U := {z}) _ _ z (mem_singleton z)
  intro i j t ht
  obtain rfl := mem_singleton_iff.mp ht
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split <;> first | apply hQ | exact analyticAt_const
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split <;> first | apply hP | exact analyticAt_const

/-- For the detection direction, only the common root itself must be real.
This permits the ambient analytic variables to include arbitrary nearby
operators. -/
theorem resultant_panelSumSquares_eq_zero_of_real_common_root
    (P : ι → ℂ[X]) (j₀ : ι) {D : ℕ} (hP : (P j₀).Monic)
    (hD : ∀ j, (P j).natDegree ≤ D) {w : ℂ} (hw : conj w = w)
    (hroot : ∀ j, (P j).IsRoot w) :
    (P j₀).resultant (panelSumSquares P) (P j₀).natDegree (D+D) = 0 := by
  rw [resultant_eq_prod_eval _ _ _ (panelSumSquares_natDegree_le P hD) (IsAlgClosed.splits _)]
  simp only [hP.leadingCoeff, one_pow, one_mul, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  exact ⟨w, (mem_roots hP.ne_zero).mpr (hroot j₀), (panelSumSquares_isRoot_iff P hw).mpr hroot⟩

/-- Local finite spectral panels bound the scale projections of the compact
collision relation. The no-persistence hypothesis on the reference slice
can be supplied by `eventually_no_panel_root_of_branch_slopes`. -/
theorem uniform_panel_collision_projection_encard_le {X : Type*} [TopologicalSpace X]
    (f : X → Z) (hf : Continuous f) (S : Set (X × (ℝ × ℝ))) (hS : IsCompact S)
    (hlocal : ∀ p ∈ S, ∃ (d : ι → ℕ) (j₀ : ι)
      (M : (j : ι) → Z × ℝ → Matrix (Fin (d j)) (Fin (d j)) ℂ),
      (∀ j i k, AnalyticAt ℝ (fun t => M j t i k) (f p.1,p.2.1)) ∧
      (∀ᶠ q in 𝓝 p, q ∈ S → ∃ w : ℝ, ∀ j, (M j (f q.1,q.2.1)).charpoly.IsRoot (w : ℂ)) ∧
      (∀ᶠ t in 𝓝 p.2.1, ∀ w, (M j₀ (f p.1,t)).charpoly.IsRoot w → conj w = w) ∧
      ¬ ∀ᶠ t in 𝓝 p.2.1, ∃ w, ∀ j, (M j (f p.1,t)).charpoly.IsRoot w) :
    ∃ N : ℕ, ∀ x, {s | ∃ E, (x,s,E) ∈ S}.encard ≤ N := by
  classical
  apply uniform_collision_projection_encard_le_of_analytic f hf S hS
  intro p hp
  obtain ⟨d,j₀,M,hM,hcov,hreal,hsep⟩ := hlocal p hp
  let P (u : Z × ℝ) (j : ι) := (M j u).charpoly
  let D := ∑ j, d j
  let R (u : Z × ℝ) := (P u j₀).resultant (panelSumSquares (P u)) (d j₀) (D+D)
  have hD (u : Z × ℝ) (j : ι) : (P u j).natDegree ≤ D := by
    simpa only [P, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, D] using
      Finset.single_le_sum (f := d) (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ j)
  refine ⟨R, analyticAt_panel_resultant j₀ M hM (D+D), ?_, ?_⟩
  · filter_upwards [hcov] with q hq hqS
    obtain ⟨w,hw⟩ := hq hqS
    simpa only [R, P, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
      resultant_panelSumSquares_eq_zero_of_real_common_root
        (P (f q.1,q.2.1)) j₀ (M j₀ (f q.1,q.2.1)).charpoly_monic (hD _)
        (Complex.conj_ofReal w) hw
  · intro hz
    apply hsep
    filter_upwards [hz,hreal] with t ht hrt
    exact (resultant_panelSumSquares_eq_zero_iff (P (f p.1,t)) j₀
      (M j₀ (f p.1,t)).charpoly_monic (hD _) hrt).mp
      (by simpa only [R, P, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using ht)

/-- The local Riesz cluster construction extends to a finite phase panel.
Detection is valid for nearby real spectral labels, and the reverse
direction requires self-adjointness only at the reference phase. -/
theorem exists_analytic_panel_operator_resultant {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ι → H →L[ℂ] H) (j₀ : ι) (μ : ℂ) (hμ : μ ≠ 0)
    (hcompact : ∀ j, IsCompactOperator (T j)) (hsym : ∀ j, IsSelfAdjoint (T j)) :
    ∃ D : (ι → H →L[ℂ] H) → ℂ, AnalyticAt ℝ D T ∧
      (∀ᶠ p : (ι → H →L[ℂ] H) × ℂ in 𝓝 (T,μ), conj p.2 = p.2 →
        (∀ j, Module.End.HasEigenvalue (p.1 j).toLinearMap p.2) → D p.1 = 0) ∧
      ∀ W ∈ 𝓝 μ, ∀ᶠ Q in 𝓝 T, IsSelfAdjoint (Q j₀) → D Q = 0 →
        ∃ ν ∈ W, ν ≠ 0 ∧ ∀ j, Module.End.HasEigenvalue (Q j).toLinearMap ν := by
  classical
  let O := H →L[ℂ] H
  let Z := ι → O
  have hcl (j : ι) := exists_parametric_matrix_cluster
    (fun Q : Z => Q j) T μ hμ
    ((ContinuousLinearMap.proj j : Z →L[ℂ] O).analyticAt T) (hcompact j) (hsym j)
  choose d M hM0 hMa hM using hcl
  let P (u : Z) (j : ι) := (M j u).charpoly
  let b := ∑ j, d j
  let D (u : Z) := (P u j₀).resultant (panelSumSquares (P u)) (d j₀) (b+b)
  have hdeg (u : Z) (j : ι) : (P u j).natDegree ≤ b := by
    simpa only [P, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, b] using
      Finset.single_le_sum (f := d) (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ j)
  have hcharts : ∀ᶠ p : Z × ℂ in 𝓝 (T,μ),
      ∀ j, Module.End.HasEigenvalue (p.1 j).toLinearMap p.2 ↔ (P p.1 j).IsRoot p.2 :=
    eventually_all.2 hM
  refine ⟨D,analyticAt_panel_resultant j₀ M (fun j i k => (hMa j i k).restrictScalars) (b+b),?_,?_⟩
  · filter_upwards [hcharts] with p hp hreal he
    simpa only [D, P, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
      resultant_panelSumSquares_eq_zero_of_real_common_root
        (P p.1) j₀ (M j₀ p.1).charpoly_monic (hdeg _) hreal (fun j => (hp j).mp (he j))
  · intro W hW
    obtain ⟨A,hA,V,hV,hAV⟩ := mem_nhds_prod_iff.mp hcharts
    have hν : {ν : ℂ | ν ≠ 0} ∈ 𝓝 μ := isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hμ
    have hroots := eventually_charpoly_roots_at_scalar (M j₀) (hM0 j₀)
      (fun i j => (hMa j₀ i j).continuousAt) (inter_mem (inter_mem hW hν) hV)
    filter_upwards [show ∀ᶠ q in 𝓝 T, q ∈ A from hA,hroots] with q hq hnear hself hz
    have hreal (w : ℂ) (hw : (P q j₀).IsRoot w) : conj w = w := by
      have hh := hAV (show (q,w) ∈ A ×ˢ V from ⟨hq,(hnear w hw).2⟩)
      exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself).conj_eigenvalue_eq_self
        ((hh j₀).mpr hw)
    obtain ⟨ν,hνroots⟩ := (resultant_panelSumSquares_eq_zero_iff (P q) j₀
      (M j₀ q).charpoly_monic (hdeg _) hreal).mp
      (by simpa only [D, P, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using hz)
    obtain ⟨⟨hνW,hνne⟩,hνV⟩ := hnear ν (hνroots j₀)
    have he := hAV (show (q,ν) ∈ A ×ˢ V from ⟨hq,hνV⟩)
    exact ⟨ν,hνW,hνne,fun j => (he j).mpr (hνroots j)⟩

end PeriodicAcoustic
