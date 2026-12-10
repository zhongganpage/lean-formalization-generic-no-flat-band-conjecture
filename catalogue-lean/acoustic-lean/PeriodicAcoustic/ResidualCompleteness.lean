import PeriodicAcoustic.ColumnRegularity
import PeriodicAcoustic.FourierDomain
import PeriodicAcoustic.PhasePeriodicity
import PeriodicAcoustic.ResidualCompactPanel
import PeriodicAcoustic.ResidualDensity
import PeriodicAcoustic.WeakModeTests
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Connecting orthogonality to shifted Fourier columns to the weak
eigen-equation, and deriving eventual finite certification from density. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- A nonzero square-summable column annihilator with finite kinetic energy
reconstructs a weak eigenfunction. -/
theorem TrigTensor.present_of_column_annihilator (A : TrigTensor) (q : Phase) (s : ℝ)
    (c : FourierL2) (hc : c ≠ 0) (hnull : ∀ n, inner ℂ (A.shiftedColumn q s n) c = 0)
    (hkin : Summable fun n => modeWeight (physicalPhase q) n * ‖c n‖^2) :
    Present A.field (physicalPhase q) (4 * Real.pi^2 * s) := by
  have hm : Summable fun n => ‖c n‖^2 := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp c.property
  obtain ⟨u, hu⟩ := (exists_formVector_iff (physicalPhase q) c).mpr ⟨hm, hkin⟩
  refine ⟨u, ?_, weak_equation_of_mode_tests A.boundedField _ u ?_⟩
  · intro hz
    apply hc
    ext m
    rw [← hu m, hz]
    rw [← mFourierBasis_repr, map_zero]
  · intro n
    have hn : n ∈ A.outgoing n := Finset.mem_insert_self _ _
    have hs := hnull n
    rw [A.inner_shiftedColumn] at hs
    have hscaled : (∑ m ∈ A.outgoing n, conj
        (A.blochEntry (physicalPhase q) m n -
          (if m = n then ((4 * Real.pi^2 * s : ℝ) : ℂ) else 0)) *
            mFourierCoeff u.val m) = 0 := by
      simp_rw [A.shifted_entry_scaled, hu, map_mul, mul_assoc, ← Finset.mul_sum]
      rw [hs, mul_zero]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib] at hscaled
    simp only [apply_ite, Complex.conj_ofReal, map_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', ite_eq_left hn] at hscaled
    rw [weakForm_outgoing]
    change _ = _ * inner ℂ (mFourierBasis (d := Fin 3) n) u.val
    rw [← HilbertBasis.repr_apply_apply, mFourierBasis_repr]
    exact sub_eq_zero.mp hscaled

/-- The quantitative mass condition fits in a single strict inequality.
After density, a sufficiently large cube works at every larger size. -/
theorem TrigTensor.eventual_residual_test_of_denseRange
    (A : TrigTensor) (q : Phase) (s a : ℝ) (K : ℕ)
    (ha : 0 < a) (hreserve : s < a * ((K : ℝ) + 1/2)^2)
    (hd : DenseRange (A.trialAction q s)) :
    ∃ J₀ ≥ K, ∃ U : Index → Index → ℂ, ∀ J ≥ J₀, ∀ T : Finset Index,
      s < a * ((K : ℝ) + 1/2)^2 *
        (1 - ∑ n ∈ modeCube K, ∑ m ∈ T, ‖A.residual q s (modeCube J) U m n‖^2) := by
  let W := a * ((K : ℝ) + 1/2)^2
  have hW : 0 < W := by dsimp [W]; positivity
  have hε : 0 < 1 - s/W := sub_pos.mpr ((div_lt_iff₀ hW).mpr (by simpa [W] using hreserve))
  obtain ⟨J₀, hJ₀, U, hU⟩ :=
    A.exists_eventual_cube_residual_lt_of_denseRange q s hd (modeCube K) K hε
  refine ⟨J₀, hJ₀, U, fun J hJ T => ?_⟩
  have hh := mul_lt_mul_of_pos_left (sub_lt_sub_left (hU J hJ T) 1) hW
  have heq : W * (1 - (1 - s/W)) = s := by
    field_simp
    ring
  rw [heq] at hh
  exact hh

/-- For a real phase of an elliptic finite Fourier tensor, omission gives
dense range on finitely supported vectors. The cutoff estimate upgrades an
orthogonal vector to the form domain, where it would be a weak eigenfunction. -/
theorem TrigTensor.denseRange_trialAction_of_omitted (A : TrigTensor)
    (q : Phase) (s a : ℝ) (ha : 0 < a) (hell : RealElliptic A.field a)
    (hq : ∀ i, |q i| ≤ 1/2)
    (homit : ¬ Present A.field (physicalPhase q) (4 * Real.pi^2 * s)) :
    DenseRange (A.trialAction q s) := by
  apply A.denseRange_trialAction_of_column_annihilator q s
  intro c hnull
  by_contra hc
  exact homit (A.present_of_column_annihilator q s c hc hnull
    (A.summable_kinetic_of_column_null q s a ha hell hq c hnull))

/-- For each omitted energy the Frobenius test succeeds on every sufficiently
large trial cube, with one trial extended by zero. Conversely, a passing
test implies omission. No a priori size for the trial cube is required. -/
theorem TrigTensor.omitted_iff_eventual_residual_test
    (A : TrigTensor) (q : Phase) (s a : ℝ) (K : ℕ)
    (ha : 0 < a) (hell : RealElliptic A.field a) (hq : ∀ i, |q i| ≤ 1/2)
    (hreserve : s < a * ((K : ℝ) + 1/2)^2) :
    (¬ Present A.field (physicalPhase q) (4 * Real.pi^2 * s)) ↔
      ∃ J₀ ≥ K, ∃ U : Index → Index → ℂ, ∀ J ≥ J₀,
        s < a * ((K : ℝ) + 1/2)^2 *
          (1 - ∑ n ∈ modeCube K, ∑ m ∈ A.residualRows (modeCube K) (modeCube J),
            ‖A.residual q s (modeCube J) U m n‖^2) := by
  constructor
  · intro homit
    obtain ⟨J₀, hK, U, hU⟩ := A.eventual_residual_test_of_denseRange q s a K ha hreserve
      (A.denseRange_trialAction_of_omitted q s a ha hell hq homit)
    exact ⟨J₀, hK, U, fun J hJ => hU J hJ _⟩
  · rintro ⟨J₀, _, U, hU⟩
    exact A.omitted_of_residual q s a K (modeCube J₀) _ U ha hell hq
      (Finset.Subset.refl _) (hU J₀ le_rfl)

/-- Pointwise omission on a compact window is equivalent to a finite menu of
rational phases and trials, all usable on a common cube and its enlargements. -/
theorem TrigTensor.compact_omission_iff_finite_rational_phase_panel (A : TrigTensor)
    (a : ℝ) (K : ℕ) (W : Set ℝ) (ha : 0 < a) (hell : RealElliptic A.field a)
    (hW : IsCompact W) (hreserve : ∀ s ∈ W, s < a * ((K : ℝ) + 1/2)^2) :
    (∀ s ∈ W, ∃ q : Phase, (∀ i, |q i| ≤ 1/2) ∧
      ¬ Present A.field (physicalPhase q) (4 * Real.pi^2 * s)) ↔
      ∃ J₀ ≥ K, ∃ (P : Finset W) (q : W → Fin 3 → ℚ) (U : W → Index → Index → ℂ),
        ∀ J ≥ J₀, ∀ s ∈ W, ∃ i ∈ P, (∀ j, |(q i j : ℝ)| ≤ 1/2) ∧
          A.strictResidualTest (fun j => (q i j : ℝ)) s a K (modeCube J) (U i) := by
  constructor
  · intro homit
    apply A.finite_rational_phase_panel_of_compact a K W hW
    intro s hs
    obtain ⟨q, hq, h⟩ := homit s hs
    obtain ⟨J, _, U, hU⟩ := (A.omitted_iff_eventual_residual_test q s a K
      ha hell hq (hreserve s hs)).mp h
    exact ⟨q, modeCube J, U, hq, hU J le_rfl⟩
  · rintro ⟨J₀, _, P, q, U, hU⟩ s hs
    obtain ⟨i, _, hq, htest⟩ := hU J₀ le_rfl s hs
    exact ⟨_, hq, A.omitted_of_residual (fun j => (q i j : ℝ)) s a K _ _ (U i) ha hell hq
      (Finset.Subset.refl _) htest⟩

/-- A compact window is free of all-phase flat energies precisely when it
admits a finite rational-phase panel of residual witnesses. -/
theorem TrigTensor.noFlatOn_iff_finite_rational_phase_panel (A : TrigTensor)
    (a : ℝ) (K : ℕ) (W : Set ℝ) (ha : 0 < a) (hell : RealElliptic A.field a)
    (hW : IsCompact W) (hreserve : ∀ s ∈ W, s < a * ((K : ℝ) + 1/2)^2) :
    NoFlatOn A.field ((fun s : ℝ => 4 * Real.pi^2 * s) '' W) ↔
      ∃ J₀ ≥ K, ∃ (P : Finset W) (q : W → Fin 3 → ℚ) (U : W → Index → Index → ℂ),
        ∀ J ≥ J₀, ∀ s ∈ W, ∃ i ∈ P, (∀ j, |(q i j : ℝ)| ≤ 1/2) ∧
          A.strictResidualTest (fun j => (q i j : ℝ)) s a K (modeCube J) (U i) := by
  rw [← A.compact_omission_iff_finite_rational_phase_panel a K W ha hell hW hreserve]
  constructor
  · intro h s hs
    obtain ⟨k, hk⟩ := h (4 * Real.pi^2 * s) ⟨s, hs, rfl⟩
    obtain ⟨q, hq, he⟩ := exists_zone_representative A k (4 * Real.pi^2 * s)
    exact ⟨q, hq, fun hp => hk (he.mp hp)⟩
  · rintro h _ ⟨s, hs, rfl⟩
    obtain ⟨q, _, hq⟩ := h s hs
    exact ⟨physicalPhase q, hq⟩

end PeriodicAcoustic
