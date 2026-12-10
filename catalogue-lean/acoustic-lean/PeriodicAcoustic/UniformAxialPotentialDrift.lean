import PeriodicAcoustic.PotentialAffineFibreEigenvectors
import PeriodicAcoustic.UniformAxialDrift

/-! Uniform axial secant estimates for physical fibres with a bounded
positive shifted potential. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem axialBackgroundPotential_symmetric (A : Field) (hA : BoundedField A)
    (hAs : ∀ x i j, A x i j = A x j i) (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W)
    (k : Phase) : (axialBackgroundOperator A hA W k).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℂ (axialBackgroundOperator A hA W k u) v =
    inner ℂ u (axialBackgroundOperator A hA W k v)
  have h : inner ℂ (W (formGraphValue k u)) (formGraphValue k v) =
      inner ℂ (formGraphValue k u) (W (formGraphValue k v)) :=
    hWs.isSymmetric (formGraphValue k u) (formGraphValue k v)
  rw [← inner_conj_symm (axialBackgroundOperator A hA W k u) v,
    inner_axialBackgroundOperator,inner_axialBackgroundOperator,map_add,
    Inertia.weakForm_conjugate hAs,inner_conj_symm,h]

private theorem axialGraphEquation_of_potential_weak (A : Field) (hA : BoundedField A)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (j : Fin 3) {r μ : ℝ} (hr : 0 < r)
    (u : formGraph k)
    (he : ∀ v : FormVector k,
      weakForm (affineField A (axialStiffnessField j) r⁻¹) v (formGraphEquiv k u) +
        inner ℂ v.val (W (formGraphValue k u)) =
        ((μ/r : ℝ) : ℂ) * inner ℂ v.val (formGraphValue k u)) :
    AxialGraphEquation k j (axialBackgroundOperator A hA W k) r μ u := by
  intro v
  let V := formGraphEquiv k v
  let U := formGraphEquiv k u
  let Q := axialStiffnessField j
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have he' := he V
  change weakForm (affineField A Q r⁻¹) V U + inner ℂ V.val (W U.val) =
    ((μ/r : ℝ) : ℂ) * inner ℂ V.val U.val at he'
  change inner ℂ (V.grad j) (U.grad j) + (r : ℂ) * inner ℂ v (axialBackgroundOperator A hA W k u) =
    (μ : ℂ) * inner ℂ V.val U.val
  rw [← weakForm_axialStiffnessField,inner_axialBackgroundOperator]
  change weakForm Q V U + (r : ℂ) * (weakForm A V U + inner ℂ V.val (W U.val)) =
    (μ : ℂ) * inner ℂ V.val U.val
  calc
    _ = (r : ℂ) * (weakForm (affineField A Q r⁻¹) V U + inner ℂ V.val (W U.val)) := by
      rw [affineField_weakForm A Q hA (axialStiffnessField_bounded j),Complex.ofReal_inv]
      field_simp
      ring
    _ = _ := by
      rw [he',Complex.ofReal_div]
      field_simp

/-- Uniform denominator for the local rescaled axial drift with shifted
potential floor b, coefficient-entry bound M and potential norm bound W₀. -/
def axialPotentialUniformDriftDenominator (a b M W₀ : ℝ) : ℝ :=
  2*max 1 ((9*M+W₀)/min a b)

theorem axialPotentialUniformDriftDenominator_pos (a b M W₀ : ℝ) :
    0 < axialPotentialUniformDriftDenominator a b M W₀ :=
  mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))

/-- The local physical axial drift, uniform over admissible bases and
bounded shifted potentials. At positive reciprocal scale r the compared
physical adjustment is r⁻¹ and its shifted energy is μ/r. -/
theorem axial_rescaled_potential_local_collision_drift_uniform
    (A : Field) (hA : BoundedField A) (hAs : ∀ x i j, A x i j = A x j i)
    (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W)
    {a b M W₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic A a)
    (hW : ComplexCoercive W b) (hM : 0 ≤ M) (hW₀ : ‖W‖ ≤ W₀)
    (hbound : ∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M)
    (k : Phase) (j : Fin 3) {r μ δ : ℝ} (hr : 0 < r) (hμ : 0 < μ) (hδ : 0 < δ)
    (hgap : ∀ n : Index, δ ≤ |momentum k n j^2-μ|) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (r,μ), p.1 ≤ r →
      PresentWithPotential (affineField A (axialStiffnessField j) p.1⁻¹) W k (p.2/p.1) →
      (δ / axialPotentialUniformDriftDenominator a b M W₀) / r * (r-p.1) ≤ μ-p.2 := by
  let H := axialBackgroundOperator A hA W k
  let c := min a b
  let ε := min (1/2) (c/(2*(‖H‖+1)))
  have hc : 0 < c := lt_min ha hb
  have hH := axialBackgroundOperator_coercive A hA W hell hW k
  have hHs := axialBackgroundPotential_symmetric A hA hAs W hWs k
  have hHnorm : ‖H‖ ≤ 9*M+W₀ :=
    (axialBackgroundOperator_norm_le_of_ae_bound A hA W k hM hbound).trans
      (add_le_add (le_refl _) hW₀)
  have hC : 0 < 2*max 1 (‖H‖/c) := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  have hC' : 2*max 1 (‖H‖/c) ≤ axialPotentialUniformDriftDenominator a b M W₀ :=
    mul_le_mul_of_nonneg_left (max_le_max_left _ (div_le_div_of_nonneg_right hHnorm hc.le)) (by norm_num)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  let Q := axialStiffnessField j
  let hQ := axialStiffnessField_bounded j
  have hEll (t : ℝ) (ht : 0 < t) : RealElliptic (affineField A Q t⁻¹) a :=
    axial_add_nonneg_elliptic A hell j (inv_nonneg.mpr ht.le)
  have hw := potentialAffine_normalized_weak_eigenvectors_graph_close A Q hA hQ
    (axialStiffnessField_symmetric j) W hWs k r⁻¹ (μ/r) (div_pos hμ hr) ha hb (hEll r hr) hAs hW ε hε
  let L (p : ℝ × ℝ) := (p.1⁻¹,p.2/p.1)
  have hL : ContinuousAt L (r,μ) :=
    (continuousAt_fst.inv₀ hr.ne').prodMk (continuousAt_snd.div continuousAt_fst hr.ne')
  have hp₀ : ∀ᶠ p : ℝ × ℝ in 𝓝 (r,μ), 0 < p.1 :=
    continuousAt_fst.tendsto.eventually (lt_mem_nhds hr)
  filter_upwards [hL.tendsto.eventually hw,hp₀] with p hp hp₀ hpr hpres
  obtain ⟨u,v,hu,hv,hu',hv',hclose⟩ := hp a ha (hEll p.1 hp₀) hpres
  have he := axialGraphEquation_of_potential_weak A hA W k j hr v hv'
  have hf := axialGraphEquation_of_potential_weak A hA W k j hp₀ u hu'
  have hd := axial_drift_of_close_graphs k j H hc hH hHs hr hpr hδ hgap hv hu he hf hclose
  have hcoef := div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hδ.le hC hC') hr.le
  exact (mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hpr)).trans hd

end PeriodicAcoustic
