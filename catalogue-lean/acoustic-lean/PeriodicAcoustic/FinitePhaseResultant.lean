import PeriodicAcoustic.FiniteClusterResultant

/-! A single real-analytic resultant detects a common energy across a
finite panel of clusters with real roots in the reference cluster. -/

noncomputable section

open Set Filter Polynomial
open scoped BigOperators Topology ComplexConjugate

namespace PeriodicAcoustic

variable {ι : Type*} [Fintype ι]

/-- On the real axis this polynomial vanishes exactly at the common
roots of all the given polynomials. -/
def panelSumSquares (P : ι → ℂ[X]) : ℂ[X] :=
  ∑ j, P j * (P j).map (starRingEnd ℂ)

theorem panelSumSquares_isRoot_iff (P : ι → ℂ[X]) {w : ℂ} (hw : conj w = w) :
    (panelSumSquares P).IsRoot w ↔ ∀ j, (P j).IsRoot w := by
  classical
  have he (j : ι) : ((P j).map (starRingEnd ℂ)).eval w = conj ((P j).eval w) := by
    conv_lhs => rw [← hw]
    exact eval_map_apply _ _
  have hsum : (panelSumSquares P).eval w = (↑(∑ j, Complex.normSq ((P j).eval w)) : ℂ) := by
    simp only [panelSumSquares, eval_finsetSum, eval_mul, he, Complex.mul_conj, Complex.ofReal_sum]
  simp only [Polynomial.IsRoot.def,hsum,Complex.ofReal_eq_zero]
  constructor
  · intro hs j
    apply Complex.normSq_eq_zero.mp
    apply le_antisymm _ (Complex.normSq_nonneg _)
    exact (Finset.single_le_sum (fun i _ => Complex.normSq_nonneg ((P i).eval w))
      (Finset.mem_univ j)).trans_eq hs
  · intro h
    exact Finset.sum_eq_zero fun j _ => Complex.normSq_eq_zero.mpr (h j)

theorem panelSumSquares_natDegree_le (P : ι → ℂ[X]) {D : ℕ} (hD : ∀ j, (P j).natDegree ≤ D) :
    (panelSumSquares P).natDegree ≤ D+D := by
  unfold panelSumSquares
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact natDegree_mul_le.trans (Nat.add_le_add (hD j) (natDegree_map_le.trans (hD j)))

theorem analyticOnNhd_panelSumSquares_coeff {U : Set ℝ} (P : ℝ → ι → ℂ[X])
    (hP : ∀ j d, AnalyticOnNhd ℝ (fun t => (P t j).coeff d) U) (d : ℕ) :
    AnalyticOnNhd ℝ (fun t => (panelSumSquares (P t)).coeff d) U := by
  classical
  intro t ht
  simp only [panelSumSquares, finsetSum_coeff, coeff_mul, coeff_map]
  apply Finset.analyticAt_fun_sum
  intro j _
  apply Finset.analyticAt_fun_sum
  intro l _
  exact (hP j l.1 t ht).mul ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hP j l.2 t ht))

/-- Fixed formal degrees make the determinant analytic even if the
sum-of-squares degree drops. All roots of the reference cluster are real. -/
theorem resultant_panelSumSquares_eq_zero_iff (P : ι → ℂ[X]) (j₀ : ι) {D : ℕ}
    (hP : (P j₀).Monic) (hD : ∀ j,(P j).natDegree ≤ D)
    (hreal : ∀ w, (P j₀).IsRoot w → conj w = w) :
    (P j₀).resultant (panelSumSquares P) (P j₀).natDegree (D+D) = 0 ↔
      ∃ w : ℂ, ∀ j, (P j).IsRoot w := by
  rw [resultant_eq_prod_eval _ _ _ (panelSumSquares_natDegree_le P hD) (IsAlgClosed.splits _)]
  simp only [hP.leadingCoeff,one_pow,one_mul,Multiset.prod_eq_zero_iff,Multiset.mem_map]
  constructor
  · rintro ⟨w,hw,hz⟩
    have hw' := (mem_roots hP.ne_zero).mp hw
    exact ⟨w,(panelSumSquares_isRoot_iff P (hreal w hw')).mp hz⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,(mem_roots hP.ne_zero).mpr (hw j₀),(panelSumSquares_isRoot_iff P (hreal w (hw j₀))).mpr hw⟩

/-- A sequence of distinct colliding material parameters forces a common
root for every nearby parameter. No labels are assigned to the roots. -/
theorem panel_common_root_of_parameter_accumulation {S : Set (ℝ × ℝ)} {s E : ℝ}
    (hacc : ∃ᶠ p : ℝ × ℝ in 𝓝 (s,E), p ∈ S ∧ p.1 ≠ s)
    {d : ι → ℕ} (j₀ : ι) (M : (j : ι) → ℝ → Matrix (Fin (d j)) (Fin (d j)) ℂ)
    (hM : ∀ j i l, AnalyticAt ℝ (fun t => M j t i l) s)
    (hreal : ∀ᶠ t in 𝓝 s, ∀ w, (M j₀ t).charpoly.IsRoot w → conj w = w)
    (hcov : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), p ∈ S → ∃ w : ℂ, ∀ j, (M j p.1).charpoly.IsRoot w) :
    ∀ᶠ t in 𝓝 s, ∃ w : ℂ, ∀ j, (M j t).charpoly.IsRoot w := by
  classical
  let P (t : ℝ) (j : ι) := (M j t).charpoly
  let D := ∑ j,d j
  let f (t : ℝ) := (P t j₀).resultant (panelSumSquares (P t)) (d j₀) (D+D)
  have hr : ∀ᶠ t in 𝓝 s, f t = 0 ↔ ∃ w : ℂ, ∀ j, (P t j).IsRoot w := by
    filter_upwards [hreal] with t ht
    have hD (j : ι) : (P t j).natDegree ≤ D := by
      simpa only [P,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,D] using Finset.single_le_sum
        (f := d) (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ j)
    simpa only [f,P,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using
      resultant_panelSumSquares_eq_zero_iff (P t) j₀ (M j₀ t).charpoly_monic hD ht
  have hP (j : ι) (i : ℕ) : AnalyticOnNhd ℝ (fun t => (P t j).coeff i) {s} :=
    analyticOnNhd_charpoly_coeff (M j) (fun l n t ht => (mem_singleton_iff.mp ht) ▸ hM j l n) i
  have ha : AnalyticAt ℝ f s := analyticOnNhd_resultant (U := {s}) _ _ (hP j₀)
    (analyticOnNhd_panelSumSquares_coeff P hP) (d j₀) (D+D) s (mem_singleton _)
  have hz : ∀ᶠ t in 𝓝 s, f t = 0 := by
    apply ha.frequently_zero_iff_eventually_zero.mp
    intro hne
    have hn := continuousAt_fst (p := (s,E)) |>.tendsto.eventually (eventually_nhdsWithin_iff.mp hne)
    have hr' := continuousAt_fst (p := (s,E)) |>.tendsto.eventually hr
    exact hacc ((hn.and (hr'.and hcov)).mono fun p ⟨hne',hrel,hc⟩ ⟨hp,hps⟩ =>
      hne' hps (hrel.mpr (hc hp)))
  exact (hr.and hz).mono fun _ ⟨hi,ht⟩ => hi.mp ht

end PeriodicAcoustic
