import PeriodicAcoustic.RationalKernelGenericity
import PeriodicAcoustic.UniformAxialPotentialDrift

/-! Uniform physical drift for constant positive semidefinite increments. -/

noncomputable section

open Filter MeasureTheory Set Matrix
open scoped Topology InnerProductSpace ComplexConjugate Matrix
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

theorem affineField_elliptic_of_nonneg_psd (A P : Field) {a s : ℝ}
    (hA : RealElliptic A a) (hP : RealElliptic P 0) (hs : 0 ≤ s) :
    RealElliptic (affineField A P s) a := by
  intro x v
  have hp := hP x v
  rw [zero_mul] at hp
  simp only [affineField, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (hA x v).trans (le_add_of_nonneg_right (mul_nonneg hs hp))

private theorem background_symmetric (A : Field) (hA : BoundedField A)
    (hAs : ∀ x i j, A x i j = A x j i) (W : CellL2 →L[ℂ] CellL2)
    (hWs : IsSelfAdjoint W) (k : Phase) :
    (axialBackgroundOperator A hA W k).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℂ (axialBackgroundOperator A hA W k u) v =
    inner ℂ u (axialBackgroundOperator A hA W k v)
  have h : inner ℂ (W (formGraphValue k u)) (formGraphValue k v) =
      inner ℂ (formGraphValue k u) (W (formGraphValue k v)) :=
    hWs.isSymmetric (formGraphValue k u) (formGraphValue k v)
  rw [← inner_conj_symm (axialBackgroundOperator A hA W k u) v,
    inner_axialBackgroundOperator, inner_axialBackgroundOperator, map_add,
    Inertia.weakForm_conjugate hAs, inner_conj_symm, h]

private theorem rescaled_equation (A P : Field) (hA : BoundedField A)
    (hP : BoundedField P) (W : CellL2 →L[ℂ] CellL2) (k : Phase)
    {r μ : ℝ} (hr : 0 < r) (u : formGraph k)
    (he : ∀ v : FormVector k,
      weakForm (affineField A P r⁻¹) v (formGraphEquiv k u) +
        inner ℂ v.val (W (formGraphValue k u)) =
        ((μ/r : ℝ) : ℂ) * inner ℂ v.val (formGraphValue k u)) (v : formGraph k) :
    weakForm P (formGraphEquiv k v) (formGraphEquiv k u) +
      (r : ℂ) * inner ℂ v (axialBackgroundOperator A hA W k u) =
      (μ : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k u) := by
  let V := formGraphEquiv k v
  let U := formGraphEquiv k u
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have he' := he V
  change weakForm (affineField A P r⁻¹) V U + inner ℂ V.val (W U.val) =
    ((μ/r : ℝ) : ℂ) * inner ℂ V.val U.val at he'
  rw [inner_axialBackgroundOperator]
  change weakForm P V U + (r : ℂ) * (weakForm A V U + inner ℂ V.val (W U.val)) =
    (μ : ℂ) * inner ℂ V.val U.val
  calc
    _ = (r : ℂ) * (weakForm (affineField A P r⁻¹) V U + inner ℂ V.val (W U.val)) := by
      rw [affineField_weakForm A P hA hP, Complex.ofReal_inv]
      field_simp
      ring
    _ = _ := by
      rw [he', Complex.ofReal_div]
      field_simp

/-- A real positive semidefinite matrix gives a pointwise nonnegative
quadratic form when regarded as a constant coefficient field. -/
theorem constantTensor_realElliptic_zero (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosSemidef) :
    RealElliptic (constantTensor (fun i j => B i j) (real_psd_symmetric hB)).field 0 := by
  intro x v
  simp only [constantTensor_field, zero_mul]
  have he : v ⬝ᵥ (B *ᵥ v) = ∑ i, ∑ j, B i j * (v i * v j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [← he]
  exact hB.dotProduct_mulVec_nonneg v

/-- At a separated Fourier energy, a constant PSD direction has a local
reciprocal-scale drift uniform over all bases and positive shifted potentials
with the specified ellipticity and norm bounds. -/
theorem constantIncrement_rescaled_potential_local_collision_drift_uniform
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosSemidef)
    (A : Field) (hA : BoundedField A) (hAs : ∀ x i j, A x i j = A x j i)
    (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W)
    {a b M W₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic A a)
    (hW : ComplexCoercive W b) (hM : 0 ≤ M) (hW₀ : ‖W‖ ≤ W₀)
    (hbound : ∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M)
    (k : Phase) {r μ δ : ℝ} (hr : 0 < r) (hμ : 0 < μ) (hδ : 0 < δ)
    (hgap : ∀ n : Index, δ ≤ |constantModeEnergy B k n-μ|) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (r,μ), p.1 ≤ r →
      PresentWithPotential (affineField A (constantTensor (fun i j => B i j) (real_psd_symmetric hB)).field p.1⁻¹)
        W k (p.2/p.1) →
      (δ / axialPotentialUniformDriftDenominator a b M W₀) / r * (r-p.1) ≤ μ-p.2 := by
  let P := (constantTensor (fun i j => B i j) (real_psd_symmetric hB)).field
  have hPb : BoundedField P := (constantTensor (fun i j => B i j) (real_psd_symmetric hB)).boundedField
  have hPs (x : Cell) (i j : Fin 3) : P x i j = P x j i := by
    simp only [P, constantTensor_field, real_psd_symmetric hB i j]
  let H := axialBackgroundOperator A hA W k
  let c := min a b
  let ε := min (1/2) (c/(2*(‖H‖+1)))
  have hc : 0 < c := lt_min ha hb
  have hH := axialBackgroundOperator_coercive A hA W hell hW k
  have hHs := background_symmetric A hA hAs W hWs k
  have hHnorm : ‖H‖ ≤ 9*M+W₀ :=
    (axialBackgroundOperator_norm_le_of_ae_bound A hA W k hM hbound).trans
      (add_le_add (le_refl _) hW₀)
  have hC : 0 < 2*max 1 (‖H‖/c) := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  have hC' : 2*max 1 (‖H‖/c) ≤ axialPotentialUniformDriftDenominator a b M W₀ :=
    mul_le_mul_of_nonneg_left (max_le_max_left _ (div_le_div_of_nonneg_right hHnorm hc.le)) (by norm_num)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hEll (t : ℝ) (ht : 0 < t) : RealElliptic (affineField A P t⁻¹) a :=
    affineField_elliptic_of_nonneg_psd A P hell (constantTensor_realElliptic_zero B hB) (inv_nonneg.mpr ht.le)
  have hw := potentialAffine_normalized_weak_eigenvectors_graph_close A P hA hPb hPs W hWs k
    r⁻¹ (μ/r) (div_pos hμ hr) ha hb (hEll r hr) hAs hW ε hε
  let L (p : ℝ × ℝ) := (p.1⁻¹,p.2/p.1)
  have hL : ContinuousAt L (r,μ) :=
    (continuousAt_fst.inv₀ hr.ne').prodMk (continuousAt_snd.div continuousAt_fst hr.ne')
  have hp₀ : ∀ᶠ p : ℝ × ℝ in 𝓝 (r,μ), 0 < p.1 :=
    continuousAt_fst.tendsto.eventually (lt_mem_nhds hr)
  filter_upwards [hL.tendsto.eventually hw, hp₀] with p hp hp₀ hpr hpres
  obtain ⟨u,v,hu,hv,hu',hv',hclose⟩ := hp a ha (hEll p.1 hp₀) hpres
  have he := rescaled_equation A P hA hPb W k hr v hv'
  have hf := rescaled_equation A P hA hPb W k hp₀ u hu' v
  have hcentral := constantMode_gap_le_rescaled_energy B (real_psd_symmetric hB) k hr.le hc H hH hgap v hv he
  have hsec : (μ-p.2)*(inner ℂ (formGraphValue k v) (formGraphValue k u)).re =
      (r-p.1)*(inner ℂ v (H u)).re := by
    have hconj := congrArg (conj : ℂ → ℂ) (he u)
    simp only [map_add, map_mul, Complex.conj_ofReal, Inertia.weakForm_conjugate hPs,
      inner_conj_symm] at hconj
    rw [show inner ℂ (H v) u = inner ℂ v (H u) from hHs v u] at hconj
    have ht := congrArg Complex.re hf
    have hr := congrArg Complex.re hconj
    simp only [Complex.add_re, Complex.re_ofReal_mul] at ht hr
    nlinarith only [ht, hr]
  have hd := drift_of_graph_secant k H hc hH hr hpr hδ hv hu hcentral hsec hclose
  have hcoef := div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hδ.le hC hC') hr.le
  exact (mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hpr)).trans hd

/-- Compact spectral separation for the constant direction gives one panel and
one positive drift constant for the whole admissible family. The same phase
works on all compact normalized energy sets. -/
theorem rationalKernelPotential_uniform_pair_drift
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosSemidef) (hn : B ≠ 0) (hker : HasRationalKernel B)
    (k₀ : Phase) (U : Set Phase) (hU : IsOpen U) (hU₀ : U.Nonempty)
    {a b M W₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ k₁ ∈ U, ∀ J : Set ℝ, IsCompact J → ∃ d > 0,
      ∀ (A : Field) (_hA : BoundedField A) (_ : ∀ x i j, A x i j = A x j i)
        (W : CellL2 →L[ℂ] CellL2) (_ : IsSelfAdjoint W),
        RealElliptic A a → ComplexCoercive W b → ‖W‖ ≤ W₀ →
        (∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) →
        ∀ r μ : ℝ, 0 < r → 0 < μ → μ ∈ J →
          ∀ᶠ p : ℝ × ℝ in 𝓝 (r,μ), p.1 ≤ r →
            PresentWithPotential (affineField A (constantTensor (fun i j => B i j) (real_psd_symmetric hB)).field p.1⁻¹)
              W k₀ (p.2/p.1) →
            PresentWithPotential (affineField A (constantTensor (fun i j => B i j) (real_psd_symmetric hB)).field p.1⁻¹)
              W k₁ (p.2/p.1) → d/r*(r-p.1) ≤ μ-p.2 := by
  obtain ⟨_,L,hL,H,hfac,c,hc,hH⟩ := rationalKernel_quadratic_factor B hB hn hker
  obtain ⟨k₁,hk₁,hgap⟩ := nonzero_integerFactor_compact_gaps B L hL H hfac c hc hH k₀ U hU hU₀
  refine ⟨k₁,hk₁,?_⟩
  intro J hJ
  obtain ⟨δ,hδ,hδJ⟩ := hgap J hJ
  refine ⟨δ / axialPotentialUniformDriftDenominator a b M W₀,
    div_pos hδ (axialPotentialUniformDriftDenominator_pos a b M W₀),?_⟩
  intro A hA hAs W hWs hell hW hW₀ hbound r μ hr hμ hμJ
  rcases hδJ μ hμJ with hg | hg
  · filter_upwards [constantIncrement_rescaled_potential_local_collision_drift_uniform B hB A hA hAs
      W hWs ha hb hell hW hM hW₀ hbound k₀ hr hμ hδ (fun n => hg _ (mem_range_self n))] with p hp
    exact fun hpr h₀ _ => hp hpr h₀
  · filter_upwards [constantIncrement_rescaled_potential_local_collision_drift_uniform B hB A hA hAs
      W hWs ha hb hell hW hM hW₀ hbound k₁ hr hμ hδ (fun n => hg _ (mem_range_self n))] with p hp
    exact fun hpr _ h₁ => hp hpr h₁

end PeriodicAcoustic
