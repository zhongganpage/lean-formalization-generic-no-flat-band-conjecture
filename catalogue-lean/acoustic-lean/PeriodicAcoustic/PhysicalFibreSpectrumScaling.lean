import PeriodicAcoustic.PhysicalFibreSpectralGap

/-! Exact change of energy units for the graph-defined unbounded operator
spectrum and the distance used by the Fourier residual certificate. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- A positive change of energy units scales the distance to the energy set. -/
theorem infDist_mul_preimage_mul (P : Set ℝ) (hP : P.Nonempty) {c : ℝ}
    (hc : 0 < c) (s : ℝ) :
    Metric.infDist (c * s) P =
      c * Metric.infDist s ((fun E : ℝ => c * E) ⁻¹' P) := by
  let N : Set ℝ := (fun E : ℝ => c * E) ⁻¹' P
  have hscale (E : ℝ) : dist (c*s) (c*E) = c * dist s E := by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc]
  have hmuldiv (E : ℝ) : c * (E/c) = E := mul_div_cancel₀ _ hc.ne'
  have hN : N.Nonempty := by
    obtain ⟨E,hE⟩ := hP
    exact ⟨E/c, by show c*(E/c) ∈ P; rwa [hmuldiv]⟩
  change Metric.infDist (c*s) P = c * Metric.infDist s N
  apply le_antisymm
  · rw [mul_comm c (Metric.infDist s N), ← div_le_iff₀ hc]
    apply (Metric.le_infDist hN).mpr
    intro E hE
    rw [div_le_iff₀ hc, mul_comm (dist s E), ← hscale]
    exact Metric.infDist_le_dist_of_mem (show c * E ∈ P from hE)
  · apply (Metric.le_infDist hP).mpr
    intro E hE
    have hEN : E/c ∈ N := by show c*(E/c) ∈ P; rwa [hmuldiv]
    calc
      c * Metric.infDist s N ≤ c * dist s (E/c) :=
        mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hEN) hc.le
      _ = dist (c*s) E := by rw [← hscale, hmuldiv]

private theorem mem_inverse_smul_graph {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →ₗ.[ℂ] H) {a : ℂ} (ha : a ≠ 0) (x y : H) :
    (x,y) ∈ (a⁻¹ • T).graph ↔ (x,a • y) ∈ T.graph := by
  simp only [LinearPMap.mem_graph_iff,LinearPMap.smul_domain,LinearPMap.smul_apply]
  constructor
  · rintro ⟨z,hz,h⟩
    refine ⟨z,hz,?_⟩
    rw [← h, smul_smul, mul_inv_cancel₀ ha, one_smul]
  · rintro ⟨z,hz,h⟩
    refine ⟨z,hz,?_⟩
    rw [h, smul_smul, inv_mul_cancel₀ ha, one_smul]

/-- Passing to a scaled operator preserves real resolvent membership after
the corresponding change of energy units. -/
theorem realOperatorResolventSet_inverse_smul_iff {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (T : H →ₗ.[ℂ] H) {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    s ∈ realOperatorResolventSet ((c : ℂ)⁻¹ • T) ↔ c*s ∈ realOperatorResolventSet T := by
  let a : ℂ := c
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hmul : a * (s : ℂ) = ((c*s : ℝ) : ℂ) := (Complex.ofReal_mul c s).symm
  let S : H →ₗ.[ℂ] H := a⁻¹ • T
  have hg x y : (x,y) ∈ S.graph ↔ (x,a • y) ∈ T.graph := mem_inverse_smul_graph T ha x y
  change s ∈ realOperatorResolventSet S ↔ c*s ∈ realOperatorResolventSet T
  constructor
  · rintro ⟨R,hright,hleft⟩
    let R' : H →L[ℂ] H := R.comp (a⁻¹ • ContinuousLinearMap.id ℂ H)
    have happ (f : H) : R' f = R (a⁻¹ • f) := rfl
    refine ⟨R',?_,?_⟩
    · intro f
      have hh := (hg _ _).mp (hright (a⁻¹ • f))
      rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ ha,one_smul,hmul,← happ] at hh
      exact hh
    · intro x y hxy
      have hh : (x,a⁻¹ • y) ∈ S.graph := (hg _ _).mpr (by
        rwa [smul_smul,mul_inv_cancel₀ ha,one_smul])
      rw [happ,smul_sub,← hmul,smul_smul,← mul_assoc,inv_mul_cancel₀ ha,one_mul]
      exact hleft _ _ hh
  · rintro ⟨R,hright,hleft⟩
    let R' : H →L[ℂ] H := R.comp (a • ContinuousLinearMap.id ℂ H)
    have happ (f : H) : R' f = R (a • f) := rfl
    refine ⟨R',?_,?_⟩
    · intro f
      apply (hg _ _).mpr
      rw [smul_add,smul_smul,hmul,happ]
      exact hright (a • f)
    · intro x y hy
      rw [happ,smul_sub,smul_smul,hmul]
      exact hleft _ _ ((hg _ _).mp hy)

/-- Rescaling the real spectral set agrees with taking the actual real
spectrum of the rescaled operator. -/
theorem normalizedRealOperatorSpectrum_eq_realOperatorSpectrum_inverse_smul {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (T : H →ₗ.[ℂ] H) {c : ℝ} (hc : c ≠ 0) :
    normalizedRealOperatorSpectrum T c = realOperatorSpectrum ((c : ℂ)⁻¹ • T) := by
  ext s
  change (c*s ∉ realOperatorResolventSet T) ↔ s ∉ realOperatorResolventSet ((c : ℂ)⁻¹ • T)
  rw [realOperatorResolventSet_inverse_smul_iff T hc s]

/-- The graph-defined normalized fibre spectrum and the physical spectrum
have exactly the expected change of distance units. -/
theorem realFibrePhysicalSpectrum_infDist_eq_normalized (A : Field)
    (hA : BoundedField A) (hsym : ∀ x i j, A x i j = A x j i)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (k : Phase)
    {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Metric.infDist (c * s) (realOperatorSpectrum (realFibreOperator A hA a ha hell k)) =
      c * Metric.infDist s
        (realOperatorSpectrum ((c : ℂ)⁻¹ • realFibreOperator A hA a ha hell k)) := by
  rw [← normalizedRealOperatorSpectrum_eq_realOperatorSpectrum_inverse_smul _ hc.ne']
  exact infDist_mul_preimage_mul _
    (realFibreOperator_realSpectrum_nonempty A hA hsym a ha hell k) hc s

/-- A spectral gap for the actual graph-defined normalized fibre gives the
physical weak inverse with the reciprocal dimensionless gap as norm bound. -/
theorem exists_fibreGapSolution_of_scaledSpectrum_infDist (A : Field)
    (hA : BoundedField A) (hsym : ∀ x i j, A x i j = A x j i)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (k : Phase)
    {c s γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hgap : γ ≤ Metric.infDist s
      (realOperatorSpectrum ((c : ℂ)⁻¹ • realFibreOperator A hA a ha hell k))) :
    ∃ R : CellL2 →L[ℂ] CellL2, ‖R‖ ≤ γ⁻¹ ∧
      ∀ f : CellL2, ∃ u : FormVector k, u.val = R f ∧
        ∀ v : FormVector k, weakForm A v u =
          (c : ℂ) * ((s : ℂ) * inner ℂ v.val u.val + inner ℂ v.val f) := by
  apply exists_fibreGapSolution_of_normalizedSpectrum_infDist A hA hsym a ha hell k hc hγ
  rwa [normalizedRealOperatorSpectrum_eq_realOperatorSpectrum_inverse_smul _ hc.ne']

end PeriodicAcoustic
