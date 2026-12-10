import PeriodicAcoustic.Class40IrrationalBridgeApproximation

/-! A fixed positive range of transverse scales has one phase-clearing
energy threshold for a fixed finite bridge. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical ENNReal

namespace PeriodicAcoustic.Class40

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem scaled_transverseQuadratic (C : Matrix (Fin 2) (Fin 2) ℝ)
    (R : ℝ) (x : TransversePhase) :
    transverseQuadratic (R • C) x = R*transverseQuadratic C x := by
  unfold transverseQuadratic
  simp only [Finset.mul_sum,Matrix.smul_apply,smul_eq_mul,mul_assoc]

/-- Dividing energy and shell width by a positive scale leaves the
retained transverse lattice labels exactly the same. -/
theorem freeTransverseShell_scale (C : Matrix (Fin 2) (Fin 2) ℝ)
    {R : ℝ} (hR : 0 < R) (p E L : ℝ) (b : TransversePhase) :
    freeTransverseShell (R • C) p E L b = freeTransverseShell C p (E/R) (L/R) b := by
  ext m
  let Q := transverseQuadratic C (b+transverseLatticeShift p m)
  change |transverseQuadratic (R • C) (b+transverseLatticeShift p m)-E| ≤ L ↔ |Q-E/R| ≤ L/R
  rw [scaled_transverseQuadratic]
  change |R*Q-E| ≤ L ↔ _
  have he : R*Q-E = R*(Q-E/R) := by field_simp
  rw [he,abs_mul,abs_of_pos hR,mul_comm R]
  exact (le_div_iff₀ hR).symm

private theorem compression_norm_le_of_nested_shells
    (C M : Matrix (Fin 2) (Fin 2) ℝ) (E E' L L' : ℝ) (b c : TransversePhase) (rows : Finset ℤ)
    (hsub : constantFiniteHopShell C E L b c rows ⊆ constantFiniteHopShell M E' L' b c rows)
    (T : CellL2 →L[ℂ] CellL2) :
    let P := constantFiniteHopShellProjection C E L b c rows
    let Q := constantFiniteHopShellProjection M E' L' b c rows
    ‖P.comp (T.comp P)‖ ≤ ‖Q.comp (T.comp Q)‖ := by
  let P := constantFiniteHopShellProjection C E L b c rows
  let Q := constantFiniteHopShellProjection M E' L' b c rows
  have hP (f : CellL2) : ‖P f‖ ≤ ‖f‖ :=
    (P.le_opNorm f).trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (constantFiniteHopShellProjection_norm_le C E L b c rows) (norm_nonneg f))
  have hPQ (f : CellL2) : P (Q f) = P f := by
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    simp only [P,Q,mFourierBasis_repr,constantFiniteHopShellProjection_coeff]
    by_cases hn : n ∈ constantFiniteHopShell C E L b c rows
    · simp only [hn,hsub hn,ite_true]
    · simp only [hn,ite_false]
  have hQP (f : CellL2) : Q (P f) = P f := by
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    simp only [P,Q,mFourierBasis_repr,constantFiniteHopShellProjection_coeff]
    by_cases hn : n ∈ constantFiniteHopShell C E L b c rows
    · simp only [hsub hn,ite_true]
    · simp only [hn,ite_false,ite_self]
  change ‖P.comp (T.comp P)‖ ≤ ‖Q.comp (T.comp Q)‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  have heq : P (T (P f)) = P ((Q.comp (T.comp Q)) (P f)) := by
    change P (T (P f)) = P (Q (T (Q (P f))))
    rw [hQP,hPQ]
  change ‖P (T (P f))‖ ≤ _
  rw [heq]
  exact (hP _).trans (((Q.comp (T.comp Q)).le_opNorm (P f)).trans
    (mul_le_mul_of_nonneg_left (hP f) (norm_nonneg _)))

/-- For every scale in a positive compact interval, the same fixed
irrational-slope bridge is small on a good phase at every sufficiently
high energy. The phase and prescribed bad set may vary with the scale. -/
theorem eventually_exists_phase_irrational_finiteAxialBridge_compression_norm_lt_scaled
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a R₀ R₁ L ε : ℝ} (ha : 0 < a) (hR₀ : 0 < R₀)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (hL : 0 ≤ L) (hε : 0 < ε) (c : TransversePhase) (hc : ∃ k : Fin 2, Irrational (c k))
    (α : Cell → ℝ) (hα : Continuous α) (z : ℂ) (rows : Finset ℤ)
    (D : Finset (ℤ × ℤ)) (hD : ∀ e ∈ D, e.1 ≠ e.2) :
    ∀ᶠ E : ℝ in atTop, ∀ R ∈ Icc R₀ R₁, ∀ B : Set TransversePhase,
      volume B ≤ ENNReal.ofReal ((2*Real.pi)^2/2) →
      ∃ b ∈ transversePhaseBox (2*Real.pi), b ∉ B ∧
        let χ := constantFiniteHopShellProjection (R • C) E L b c rows
        ‖χ.comp ((finiteAxialBridge α hα z D).comp χ)‖ < ε := by
  let L' := L/R₀
  have h := eventually_exists_phase_irrational_finiteAxialBridge_compression_norm_lt C hCsym ha hell
    (div_nonneg hL hR₀.le) hε c hc α hα z rows D hD
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  let Q := max T 0
  filter_upwards [eventually_ge_atTop (R₁*Q)] with E hE
  intro R hR B hB
  have hRpos : 0 < R := hR₀.trans_le hR.1
  have he : T ≤ E/R := (le_max_left _ _).trans
    ((le_div_iff₀ hRpos).mpr (by
      rw [mul_comm Q R]
      exact (mul_le_mul_of_nonneg_right hR.2 (le_max_right _ _)).trans hE))
  obtain ⟨b,hb,hB',hsmall⟩ := hT (E/R) he B hB
  refine ⟨b,hb,hB',?_⟩
  have hwidth : L/R ≤ L' := div_le_div_of_nonneg_left hL hR₀ hR.1
  have hsub : constantFiniteHopShell (R • C) E L b c rows ⊆
      constantFiniteHopShell C (E/R) L' b c rows := by
    intro n hn
    refine ⟨hn.1,?_⟩
    have hn' := hn.2
    rw [freeTransverseShell_scale C hRpos] at hn'
    change |freeTransverseEnergy C (2*Real.pi) (shiftedTransversePhase b c (n 0))
      (finiteHopTransverseIndex n)-E/R| ≤ L/R at hn'
    exact hn'.trans hwidth
  exact (compression_norm_le_of_nested_shells (R • C) C E (E/R) L L' b c rows hsub
    (finiteAxialBridge α hα z D)).trans_lt hsmall

end PeriodicAcoustic.Class40
