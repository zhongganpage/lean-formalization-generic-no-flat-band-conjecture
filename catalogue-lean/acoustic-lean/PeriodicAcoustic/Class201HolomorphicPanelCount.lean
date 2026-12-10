import PeriodicAcoustic.Class201PanelCollision
import PeriodicAcoustic.HolomorphicCollisionCounting

/-! On real data each compact self-adjoint cluster polynomial has real
coefficients. The unstarred sum of its squares therefore gives a
holomorphic detector valid for counting collisions of whole panels. -/

noncomputable section

open Set Filter Module Polynomial
open scoped Topology ENat ComplexConjugate BigOperators

namespace PeriodicAcoustic

open private complex_analyticAt_det complex_analyticAt_charpoly_coeff
  tendstoLocallyUniformlyOn_of_jointContinuousAt
  from PeriodicAcoustic.HolomorphicCollisionResultant

private theorem map_conj_of_real_roots {p : ℂ[X]} (hp : p.Monic)
    (hreal : ∀ w, p.IsRoot w → conj w = w) : p.map (starRingEnd ℂ) = p := by
  have hprod : ∀ s : Multiset ℂ, (∀ w ∈ s, conj w = w) →
      ((s.map (fun w => X - C w)).prod : ℂ[X]).map (starRingEnd ℂ) =
        (s.map (fun w => X - C w)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro hs
      have ha : (starRingEnd ℂ) a = a := hs a (by simp)
      have ht (w : ℂ) (hw : w ∈ s) : conj w = w := hs w (Multiset.mem_cons_of_mem hw)
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ha, ih ht]
  have hrepr := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
  exact (congrArg (fun q : ℂ[X] => q.map (starRingEnd ℂ)) hrepr).trans
    ((hprod p.roots (fun w hw => hreal w ((mem_roots hp.ne_zero).mp hw))).trans hrepr.symm)

variable {ι : Type*} [Fintype ι]

private def panelSquares (P : ι → ℂ[X]) : ℂ[X] := ∑ j, P j * P j

private theorem panelSquares_degree (P : ι → ℂ[X]) {d : ℕ}
    (h : ∀ j, (P j).natDegree ≤ d) : (panelSquares P).natDegree ≤ d+d := by
  unfold panelSquares
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact natDegree_mul_le.trans (Nat.add_le_add (h j) (h j))

private theorem analyticAt_panelSquares_resultant {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {d : ι → ℕ} (j₀ : ι) (M : (j : ι) → Z → Matrix (Fin (d j)) (Fin (d j)) ℂ)
    {z : Z} (hM : ∀ j i l, AnalyticAt ℂ (fun t => M j t i l) z) (D : ℕ) :
    AnalyticAt ℂ (fun t => (M j₀ t).charpoly.resultant
      (panelSquares (fun j => (M j t).charpoly)) (d j₀) D) z := by
  have hP (j : ι) (k : ℕ) : AnalyticAt ℂ (fun t => (M j t).charpoly.coeff k) z :=
    complex_analyticAt_charpoly_coeff (M j) (hM j) k
  have hQ (k : ℕ) : AnalyticAt ℂ
      (fun t => (panelSquares (fun j => (M j t).charpoly)).coeff k) z := by
    classical
    simp only [panelSquares, finsetSum_coeff, coeff_mul]
    apply Finset.analyticAt_fun_sum
    intro j _
    apply Finset.analyticAt_fun_sum
    intro l _
    exact (hP j l.1).mul (hP j l.2)
  apply complex_analyticAt_det
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split <;> first | apply hQ | exact analyticAt_const
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split <;> first | apply hP | exact analyticAt_const

/-- A holomorphic function of the panel operators detects all nearby
common eigenvalues. At real self-adjoint operator data its zero conversely
gives a common eigenvalue in a neighborhood of the reference label. -/
theorem class201_exists_holomorphic_panel_operator_resultant {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ι → H →L[ℂ] H) (j₀ : ι) (μ : ℂ) (hμ : μ ≠ 0)
    (hcompact : ∀ j, IsCompactOperator (T j)) (hsym : ∀ j, IsSelfAdjoint (T j)) :
    ∃ D : (ι → H →L[ℂ] H) → ℂ, AnalyticAt ℂ D T ∧
      (∀ᶠ p : (ι → H →L[ℂ] H) × ℂ in 𝓝 (T,μ),
        (∀ j, End.HasEigenvalue (p.1 j).toLinearMap p.2) → D p.1 = 0) ∧
      ∀ W ∈ 𝓝 μ, ∀ᶠ Q in 𝓝 T, (∀ j, IsSelfAdjoint (Q j)) → D Q = 0 →
        ∃ ν ∈ W, ν ≠ 0 ∧ ∀ j, End.HasEigenvalue (Q j).toLinearMap ν := by
  classical
  let O := H →L[ℂ] H
  let Z := ι → O
  have hcl (j : ι) := exists_parametric_matrix_cluster (fun Q : Z => Q j) T μ hμ
    ((ContinuousLinearMap.proj j : Z →L[ℂ] O).analyticAt T) (hcompact j) (hsym j)
  choose d M hM0 hMa hM using hcl
  let P (u : Z) (j : ι) := (M j u).charpoly
  let b := ∑ j, d j
  let D (u : Z) := (P u j₀).resultant (panelSquares (P u)) (d j₀) (b+b)
  have hdeg (u : Z) (j : ι) : (P u j).natDegree ≤ b := by
    simpa only [P, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, b] using
      Finset.single_le_sum (f := d) (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ j)
  have hcharts : ∀ᶠ p : Z × ℂ in 𝓝 (T,μ),
      ∀ j, End.HasEigenvalue (p.1 j).toLinearMap p.2 ↔ (P p.1 j).IsRoot p.2 :=
    eventually_all.2 hM
  refine ⟨D,analyticAt_panelSquares_resultant j₀ M hMa (b+b),?_,?_⟩
  · filter_upwards [hcharts] with p hp he
    have hw (j : ι) := (hp j).mp (he j)
    let C₀ := P p.1 j₀
    have hC₀ : C₀.Monic := (M j₀ p.1).charpoly_monic
    have hD : D p.1 = C₀.resultant (panelSquares (P p.1)) C₀.natDegree (b+b) := by
      dsimp [D,C₀,P]
      rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
    rw [hD,resultant_eq_prod_eval _ _ _ (panelSquares_degree (P p.1) (hdeg p.1)) (IsAlgClosed.splits _)]
    simp only [hC₀.leadingCoeff, one_pow, one_mul, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    refine ⟨p.2, (mem_roots hC₀.ne_zero).mpr (hw j₀), ?_⟩
    simp only [panelSquares, eval_finsetSum, eval_mul]
    apply Finset.sum_eq_zero
    intro j _
    rw [show (P p.1 j).eval p.2 = 0 from hw j,zero_mul]
  · intro W hW
    obtain ⟨A,hA,V,hV,hAV⟩ := mem_nhds_prod_iff.mp hcharts
    have hν : {ν : ℂ | ν ≠ 0} ∈ 𝓝 μ := isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hμ
    have hroots := eventually_all.mpr fun j => eventually_charpoly_roots_at_scalar (M j) (hM0 j)
      (fun i l => (hMa j i l).continuousAt) (inter_mem (inter_mem hW hν) hV)
    filter_upwards [show ∀ᶠ q in 𝓝 T, q ∈ A from hA,hroots] with q hq hnear hself hz
    have hreal (j : ι) (w : ℂ) (hw : (P q j).IsRoot w) : conj w = w := by
      have hh := hAV (show (q,w) ∈ A ×ˢ V from ⟨hq,(hnear j w hw).2⟩)
      exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hself j)).conj_eigenvalue_eq_self
        ((hh j).mpr hw)
    have hfix (j : ι) : (P q j).map (starRingEnd ℂ) = P q j :=
      map_conj_of_real_roots ((M j q).charpoly_monic) (hreal j)
    have hsq : panelSquares (P q) = panelSumSquares (P q) := by
      simp only [panelSquares, panelSumSquares, hfix]
    have hzero : (P q j₀).resultant (panelSumSquares (P q)) (P q j₀).natDegree (b+b) = 0 := by
      rw [← hsq]
      simpa only [D, P, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using hz
    obtain ⟨ν,hνroots⟩ := (resultant_panelSumSquares_eq_zero_iff (P q) j₀
      (M j₀ q).charpoly_monic (hdeg q) (hreal j₀)).mp hzero
    obtain ⟨⟨hνW,hνne⟩,hνV⟩ := hnear j₀ ν (hνroots j₀)
    have he := hAV (show (q,ν) ∈ A ×ˢ V from ⟨hq,hνV⟩)
    exact ⟨ν,hνW,hνne,fun j => (he j).mpr (hνroots j)⟩

/-- Jointly continuous holomorphic curves of compact operators have
a uniform finite panel-collision bound once every real limiting collision
fails persistence on a neighborhood. -/
theorem class201_uniform_panel_curve_collisions_of_nonpersistence
    {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : ι → X → ℂ → H →L[ℂ] H) (j₀ : ι)
    {V : Set ℂ} (hV : IsOpen V)
    (hcT : ∀ j x z, z ∈ V → ContinuousAt (Function.uncurry (T j)) (x,z))
    (haT : ∀ j x, DifferentiableOn ℂ (T j x) V)
    (S : Set (X × (ℝ × ℝ))) (hS : IsCompact S) (μ : ℝ × ℝ → ℂ)
    (hcentre : ∀ p ∈ S, (p.2.1 : ℂ) ∈ V ∧ ContinuousAt μ p.2 ∧ μ p.2 ≠ 0)
    (hoperators : ∀ j x (s : ℝ), (s : ℂ) ∈ V →
      IsCompactOperator (T j x s) ∧ IsSelfAdjoint (T j x s))
    (hcoll : ∀ p ∈ S, ∀ j, End.HasEigenvalue (T j p.1 p.2.1).toLinearMap (μ p.2))
    (hnon : ∀ p ∈ S, ¬ (∀ A ∈ 𝓝 (μ p.2), ∀ᶠ t : ℝ in 𝓝 p.2.1,
      ∃ ν ∈ A, ν ≠ 0 ∧ ∀ j, End.HasEigenvalue (T j p.1 t).toLinearMap ν)) :
    ∃ N : ℕ, ∀ x, {s | ∃ E, (x,s,E) ∈ S}.encard ≤ N := by
  apply uniform_collision_projection_encard_le_of_holomorphic S hS
  intro p hp
  let x := p.1
  let s := p.2.1
  let Q (w : X × ℂ) (j : ι) := T j w.1 w.2
  have hs : (s : ℂ) ∈ V := (hcentre p hp).1
  obtain ⟨_,hcμ,hμ⟩ := hcentre p hp
  obtain ⟨d,hd,hfor,hrev⟩ := class201_exists_holomorphic_panel_operator_resultant (Q (x,s)) j₀
    (μ p.2) hμ (fun j => (hoperators j x s hs).1) (fun j => (hoperators j x s hs).2)
  let D (y : X) (z : ℂ) := d (Q (y,z))
  have hcQ (z : ℂ) (hz : z ∈ V) : ContinuousAt Q (x,z) :=
    continuousAt_pi.mpr fun j => hcT j x z hz
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp
    ((hcQ s hs).tendsto.eventually hd.eventually_analyticAt)
  obtain ⟨W,hW,hoW,hsW⟩ := mem_nhds_iff.mp (inter_mem hB (hV.mem_nhds hs))
  refine ⟨W,D,hoW,hsW,?_,?_,?_,?_⟩
  · filter_upwards [show ∀ᶠ y in 𝓝 x, y ∈ A from hA] with y hy
    intro z hz
    have hzV := (hW hz).2
    have hQ : AnalyticAt ℂ (fun w : ℂ => Q (y,w)) z :=
      AnalyticAt.pi fun j => (haT j y).analyticOnNhd hV z hzV
    exact ((hAB (show (y,z) ∈ A ×ˢ B from ⟨hy,(hW hz).1⟩)).comp
      (f := fun w : ℂ => Q (y,w)) hQ).differentiableAt.differentiableWithinAt
  · apply tendstoLocallyUniformlyOn_of_jointContinuousAt hoW
    intro z hz
    exact (hAB ⟨mem_of_mem_nhds hA, (hW hz).1⟩).continuousAt.comp (hcQ z (hW hz).2)
  · intro hz
    apply hnon p hp
    intro A hA
    have hQreal : ContinuousAt (fun t : ℝ => Q (x,(t : ℂ))) s :=
      (hcQ s hs).comp (f := fun t : ℝ => (x,(t : ℂ)))
        (continuousAt_const.prodMk Complex.continuous_ofReal.continuousAt)
    have hsV : ∀ᶠ t : ℝ in 𝓝 s, (t : ℂ) ∈ V :=
      Complex.continuous_ofReal.continuousAt.tendsto.eventually (hV.mem_nhds hs)
    filter_upwards [Complex.continuous_ofReal.continuousAt.tendsto.eventually hz,
      hQreal.tendsto.eventually (hrev A hA), hsV] with t ht htD htV
    exact htD (fun j => (hoperators j x t htV).2) ht
  · let F (q : X × (ℝ × ℝ)) := (q.1,(q.2.1 : ℂ))
    have hF : ContinuousAt F p := continuousAt_fst.prodMk
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_fst.comp continuousAt_snd))
    have hc : ContinuousAt (fun q => (Q (F q), μ q.2)) p :=
      ((hcQ s hs).comp (f := F) hF).prodMk (hcμ.comp continuousAt_snd)
    filter_upwards [hc.tendsto.eventually hfor] with q hq hqS
    exact hq (hcoll q hqS)

end PeriodicAcoustic
