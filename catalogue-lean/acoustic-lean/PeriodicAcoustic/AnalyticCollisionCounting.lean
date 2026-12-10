import PeriodicAcoustic.AnalyticNullProjections
import PeriodicAcoustic.FiniteClusterResultant
import PeriodicAcoustic.UniformCollisionCounting

/-! Joint analytic collision certificates imply a uniform number of real
collision parameters on a compact relation. -/

noncomputable section

open Set Filter Polynomial
open scoped ENat Topology

namespace PeriodicAcoustic

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem analyticAt_parametric_charpoly_coeff {n : ℕ} (M : Z → Matrix (Fin n) (Fin n) ℂ)
    {z : Z} (hM : ∀ i j, AnalyticAt ℝ (fun t => M t i j) z) (l : ℕ) :
    AnalyticAt ℝ (fun t => (M t).charpoly.coeff l) z := by
  classical
  by_cases h : l ≤ n
  · have hf (t : Z) := (M t).charpoly_coeff_eq_sum_minors (n-l) (by simp)
    simp only [Fintype.card_fin,Nat.sub_sub_self h] at hf
    simp_rw [hf]
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_sum
    intro s _
    exact analyticOnNhd_det (U := {z}) (fun t => (M t).submatrix (Subtype.val : s → Fin n) Subtype.val)
      (fun i j y hy => (mem_singleton_iff.mp hy) ▸ hM i j) z (mem_singleton z)
  · have hf (t : Z) : (M t).charpoly.coeff l = 0 :=
      coeff_eq_zero_of_natDegree_lt (by simpa [(M t).charpoly_natDegree_eq_dim] using Nat.lt_of_not_ge h)
    simp_rw [hf]
    exact analyticAt_const

/-- The finite spectral resultant is analytic in any real normed-space
parameter if the two fixed-size matrices are entrywise analytic. -/
theorem analyticAt_parametric_resultant {m n : ℕ} (M : Z → Matrix (Fin m) (Fin m) ℂ)
    (N : Z → Matrix (Fin n) (Fin n) ℂ) {z : Z}
    (hM : ∀ i j, AnalyticAt ℝ (fun t => M t i j) z)
    (hN : ∀ i j, AnalyticAt ℝ (fun t => N t i j) z) :
    AnalyticAt ℝ (fun t => (M t).charpoly.resultant (N t).charpoly m n) z := by
  apply analyticOnNhd_det (U := {z}) _ _ z (mem_singleton z)
  intro i j t ht
  obtain rfl := mem_singleton_iff.mp ht
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
    split <;> first | exact analyticAt_parametric_charpoly_coeff N hN _ | exact analyticAt_const
  | right j =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
    split <;> first | exact analyticAt_parametric_charpoly_coeff M hM _ | exact analyticAt_const

private theorem analyticAt_normSq {z : Z} {D : Z → ℂ} (hD : AnalyticAt ℝ D z) :
    AnalyticAt ℝ (fun t => Complex.normSq (D t)) z := by
  have hr := (Complex.reCLM.analyticAt _).comp hD
  have hi := (Complex.imCLM.analyticAt _).comp hD
  exact (hr.mul hr).add (hi.mul hi)

/-- A compact relation whose collisions are locally detected by analytic
functions with nonzero adjustment germs has uniformly bounded sections.
The data parameters need only map continuously into the analytic domain. -/
theorem uniform_collision_projection_encard_le_of_analytic {X Z : Type*}
    [TopologicalSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : X → Z) (hf : Continuous f) (S : Set (X × (ℝ × ℝ))) (hS : IsCompact S)
    (hlocal : ∀ p ∈ S, ∃ D : Z × ℝ → ℂ, AnalyticAt ℝ D (f p.1,p.2.1) ∧
      (∀ᶠ q in 𝓝 p, q ∈ S → D (f q.1,q.2.1) = 0) ∧
      ¬ ∀ᶠ s in 𝓝 p.2.1, D (f p.1,s) = 0) :
    ∃ N : ℕ, ∀ x, {s | ∃ E, (x,s,E) ∈ S}.encard ≤ N := by
  apply uniform_collision_projection_encard_le S hS
  intro p hp
  obtain ⟨D,hD,hzero,hne⟩ := hlocal p hp
  let G (q : Z × ℝ) := Complex.normSq (D q)
  have hG : AnalyticAt ℝ G (f p.1,p.2.1) := analyticAt_normSq hD
  let g (s : ℝ) := G (f p.1,s)
  have hg : AnalyticAt ℝ g p.2.1 := hG.comp (f := fun s : ℝ => (f p.1,s)) (analyticAt_const.prod analyticAt_id)
  have hord : analyticOrderAt g p.2.1 ≠ ⊤ := by
    intro htop
    apply hne
    filter_upwards [analyticOrderAt_eq_top.mp htop] with t ht
    exact Complex.normSq_eq_zero.mp ht
  let m := analyticOrderNatAt g p.2.1
  have hm : phaseJet G m (f p.1,p.2.1) ≠ 0 :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg |>.mp (Nat.cast_analyticOrderNatAt hord).symm).2
  have hnear : ∀ᶠ q in 𝓝 (f p.1,p.2.1), AnalyticAt ℝ G q ∧ phaseJet G m q ≠ 0 :=
    hG.eventually_analyticAt.and ((analyticAt_phaseJet G m hG).continuousAt.eventually_ne hm)
  let J (q : X × (ℝ × ℝ)) := (f q.1,q.2.1)
  have hJ : Continuous J := (hf.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  have hgood := (hJ.continuousAt.tendsto.eventually hnear).and hzero
  obtain ⟨U,hU,V,hV,hbox⟩ := mem_nhds_prod_iff.mp hgood
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hP
  obtain ⟨U₀,hU₀,hUopen,hpU⟩ := mem_nhds_iff.mp hU
  obtain ⟨W,hW,hWopen,hpW⟩ := mem_nhds_iff.mp hQ
  have hsub' (x : X) (hx : x ∈ U₀) (s : ℝ) (hs : s ∈ Ioo a b) (E : ℝ) (hE : E ∈ W) :
      (AnalyticAt ℝ G (f x,s) ∧ phaseJet G m (f x,s) ≠ 0) ∧
        ((x,s,E) ∈ S → D (f x,s) = 0) :=
    hbox (show (x,s,E) ∈ U ×ˢ V from ⟨hU₀ hx,hPQ ⟨hsub hs,hW hE⟩⟩)
  refine ⟨U₀,a,b,W,m,fun x s => G (f x,s),hUopen,hWopen,hpU,hab,hpW,?_,?_,?_⟩
  · intro x hx l _ t ht
    have h := (hsub' x hx t ht p.2.2 hpW).1.1
    have hh := (analyticAt_phaseJet G l h).comp (f := fun s : ℝ => (f x,s)) (analyticAt_const.prod analyticAt_id)
    exact hh.continuousAt.continuousWithinAt
  · exact fun x hx s hs => (hsub' x hx s hs p.2.2 hpW).1.2
  · exact fun x hx s hs E hE h => Complex.normSq_eq_zero.mpr ((hsub' x hx s hs E hE).2 h)

end PeriodicAcoustic
