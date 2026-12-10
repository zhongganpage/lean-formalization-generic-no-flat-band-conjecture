import PeriodicAcoustic.AnalyticPersistence
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Compactness.Lindelof

/-! An analytic determinant detecting collisions between two finite spectral clusters.
The roots can cross or have multiplicity. -/

noncomputable section

open Set Polynomial

namespace PeriodicAcoustic

/-- Entrywise analytic matrices have coefficientwise analytic characteristic polynomials. -/
theorem analyticOnNhd_charpoly_coeff {n : ℕ} {U : Set ℝ} (M : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, AnalyticOnNhd ℝ (fun t => M t i j) U) (l : ℕ) :
    AnalyticOnNhd ℝ (fun t => (M t).charpoly.coeff l) U := by
  classical
  by_cases h : l ≤ n
  · have hf (t : ℝ) := (M t).charpoly_coeff_eq_sum_minors (n-l) (by simp)
    simp only [Fintype.card_fin, Nat.sub_sub_self h] at hf
    simp_rw [hf]
    intro t ht
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_sum
    intro s _
    exact analyticOnNhd_det (fun t => (M t).submatrix (Subtype.val : s → Fin n) Subtype.val)
      (fun i j => hM i j) t ht
  · have hf (t : ℝ) : (M t).charpoly.coeff l = 0 :=
      coeff_eq_zero_of_natDegree_lt (by simpa [(M t).charpoly_natDegree_eq_dim] using Nat.lt_of_not_ge h)
    simp_rw [hf]
    exact analyticOnNhd_const

/-- For fixed formal degrees, the Sylvester determinant depends analytically on the coefficients. -/
theorem analyticOnNhd_resultant {U : Set ℝ} (p q : ℝ → ℂ[X])
    (hp : ∀ j, AnalyticOnNhd ℝ (fun t => (p t).coeff j) U)
    (hq : ∀ j, AnalyticOnNhd ℝ (fun t => (q t).coeff j) U) (m n : ℕ) :
    AnalyticOnNhd ℝ (fun t => (p t).resultant (q t) m n) U := by
  apply analyticOnNhd_det
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split <;> first | apply hq | exact analyticOnNhd_const
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split <;> first | apply hp | exact analyticOnNhd_const

/-- The resultant detects common roots over ℂ, including multiple roots. -/
theorem resultant_eq_zero_iff_common_root {p q : ℂ[X]} (hp : p ≠ 0) :
    p.resultant q = 0 ↔ ∃ e : ℂ, p.IsRoot e ∧ q.IsRoot e := by
  rw [resultant_eq_zero_iff, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ p q]
  simp [hp, Polynomial.IsRoot.def, aeval_def]

/-- The finite matrices can have different sizes. Their collision set on a connected
real parameter domain is countable as soon as one parameter has disjoint spectra. -/
theorem finiteCluster_collisions_countable {m n : ℕ} {U : Set ℝ} (hU : IsPreconnected U)
    (M : ℝ → Matrix (Fin m) (Fin m) ℂ) (N : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, AnalyticOnNhd ℝ (fun t => M t i j) U)
    (hN : ∀ i j, AnalyticOnNhd ℝ (fun t => N t i j) U)
    {s : ℝ} (hs : s ∈ U)
    (hsep : ¬ ∃ e : ℂ, (M s).charpoly.IsRoot e ∧ (N s).charpoly.IsRoot e) :
    {t ∈ U | ∃ e : ℂ, (M t).charpoly.IsRoot e ∧ (N t).charpoly.IsRoot e}.Countable := by
  let f (t : ℝ) := (M t).charpoly.resultant (N t).charpoly m n
  have ha : AnalyticOnNhd ℝ f U := analyticOnNhd_resultant _ _
    (analyticOnNhd_charpoly_coeff M hM) (analyticOnNhd_charpoly_coeff N hN) m n
  have hr (t : ℝ) : f t = 0 ↔ ∃ e : ℂ, (M t).charpoly.IsRoot e ∧ (N t).charpoly.IsRoot e := by
    simpa [f, Matrix.charpoly_natDegree_eq_dim] using
      (resultant_eq_zero_iff_common_root (q := (N t).charpoly) ((M t).charpoly_monic.ne_zero))
  have hd := (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected hU).resolve_left
    (fun he => hsep ((hr s).mp (he hs)))
  have hc : ({t | f t = 0} ∩ U).Countable :=
    IsLindelof.of_coe.countable_of_isDiscrete (isDiscrete_of_codiscreteWithin hd)
  apply hc.mono
  rintro t ⟨ht, he⟩
  exact ⟨(hr t).mpr he, ht⟩

end PeriodicAcoustic
