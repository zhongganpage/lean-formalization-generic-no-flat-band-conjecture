import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.Continuity

/-! Fourier compression of a diagonal operator plus a bounded perturbation.

Only the exact coefficient equation is needed from a weak eigenvector.
The finite comparison ultimately concerns ordinary Hermitian eigenvalues. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace PeriodicAcoustic.Class37

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Eventual membership transfers a uniform finite-section measure bound.
Neither the target incidence set nor the finite incidence sets need to
be assumed measurable for this outer-measure inequality. -/
theorem measure_le_of_eventual_finite_incidence {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (B : Set X) (F : ℕ → Set X) (C : ℝ≥0∞)
    (hB : ∀ x ∈ B, ∀ᶠ n in atTop, x ∈ F n)
    (hF : ∀ n, μ (F n) ≤ C) : μ B ≤ C := by
  let T (N : ℕ) := ⋂ n ≥ N, F n
  have hmon : Monotone T := by
    intro N M hNM x hx
    exact mem_iInter₂.mpr fun n hn => mem_iInter₂.mp hx n (hNM.trans hn)
  have hsub : B ⊆ ⋃ N, T N := by
    intro x hx
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hB x hx)
    exact mem_iUnion.mpr ⟨N,mem_iInter₂.mpr hN⟩
  refine (measure_mono hsub).trans ?_
  rw [hmon.measure_iUnion]
  exact iSup_le fun N => (measure_mono (iInter₂_subset N le_rfl)).trans (hF N)

omit [InnerProductSpace ℂ H] [NormedAddCommGroup H] in
private theorem finite_eigenvalue_residual_lower
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) (hT : T.IsSymmetric)
    (E : ℝ) {g : ℝ} (hg : 0 ≤ g)
    (hgap : ∀ i, g ≤ |hT.eigenvalues rfl i-E|) (u : V) :
    g*‖u‖ ≤ ‖T u-(E : ℂ) • u‖ := by
  let b := hT.eigenvectorBasis rfl
  apply (sq_le_sq₀ (mul_nonneg hg (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow,← b.repr.norm_map u,← b.repr.norm_map (T u-(E : ℂ) • u),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hr : b.repr (T u-(E : ℂ) • u) i =
      (((hT.eigenvalues rfl i-E : ℝ) : ℂ)) * b.repr u i := by
    simp only [map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
      b,LinearMap.IsSymmetric.eigenvectorBasis_apply_self_apply,Complex.ofReal_sub]
    exact (sub_mul _ _ _).symm
  rw [hr,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ hg (abs_nonneg _)).mpr (hgap i)) (sq_nonneg _)

/-- The finite Hermitian spectrum meets the open window if a nonzero
trial vector has residual smaller than the radius times its norm. -/
theorem exists_finite_eigenvalue_of_small_residual
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) (hT : T.IsSymmetric)
    (E : ℝ) {g : ℝ} (hg : 0 ≤ g) (u : V)
    (hres : ‖T u-(E : ℂ) • u‖ < g*‖u‖) :
    ∃ i, |hT.eigenvalues rfl i-E| < g := by
  by_contra! hm
  exact (not_lt_of_ge (finite_eigenvalue_residual_lower T hT E hg hm u)) hres

variable (b : HilbertBasis ι ℂ H) (S : Finset ι)

private def finiteAnalysis : H →ₗ[ℂ] EuclideanSpace ℂ S where
  toFun u := WithLp.toLp 2 (fun i : S => b.repr u i)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

private def finiteSynthesis : EuclideanSpace ℂ S →ₗ[ℂ] H where
  toFun z := ∑ i : S, z i • b i
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [smul_smul,Finset.smul_sum]

@[simp] private theorem finiteAnalysis_apply (u : H) (i : S) :
    finiteAnalysis b S u i = b.repr u i := rfl

private theorem finiteAnalysis_norm_le (u : H) : ‖finiteAnalysis b S u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  simp only [finiteAnalysis_apply,HilbertBasis.repr_apply_apply]
  exact (S.sum_coe_sort (fun i => ‖inner ℂ (b i) u‖^2)).le.trans
    (b.orthonormal.sum_inner_products_le u)

private theorem finiteSynthesis_finiteAnalysis (u : H) :
    finiteSynthesis b S (finiteAnalysis b S u) = ∑ i ∈ S, b.repr u i • b i := by
  exact S.sum_coe_sort (fun i => b.repr u i • b i)

private theorem inner_finiteSynthesis (z : EuclideanSpace ℂ S) (u : H) :
    inner ℂ (finiteSynthesis b S z) u = inner ℂ z (finiteAnalysis b S u) := by
  simp only [finiteSynthesis,LinearMap.coe_mk,AddHom.coe_mk,sum_inner,inner_smul_left,
    PiLp.inner_apply,finiteAnalysis_apply,HilbertBasis.repr_apply_apply,RCLike.inner_apply']

private theorem inner_finiteAnalysis (u : H) (z : EuclideanSpace ℂ S) :
    inner ℂ (finiteAnalysis b S u) z = inner ℂ u (finiteSynthesis b S z) := by
  calc
    _ = star (inner ℂ z (finiteAnalysis b S u)) := (inner_conj_symm _ _).symm
    _ = star (inner ℂ (finiteSynthesis b S z) u) := congrArg star (inner_finiteSynthesis b S z u).symm
    _ = _ := inner_conj_symm _ _

private theorem finiteAnalysis_finiteSynthesis (z : EuclideanSpace ℂ S) :
    finiteAnalysis b S (finiteSynthesis b S z) = z := by
  ext i
  have h := b.orthonormal.comp ((↑) : S → ι) Subtype.val_injective
  simpa only [finiteAnalysis_apply,HilbertBasis.repr_apply_apply,Function.comp_def,finiteSynthesis,
    LinearMap.coe_mk,AddHom.coe_mk] using h.inner_right_fintype z i

private theorem finiteSynthesis_norm (z : EuclideanSpace ℂ S) : ‖finiteSynthesis b S z‖ = ‖z‖ := by
  have h := inner_finiteSynthesis b S z (finiteSynthesis b S z)
  rw [finiteAnalysis_finiteSynthesis] at h
  have hs : ‖finiteSynthesis b S z‖^2 = ‖z‖^2 := by
    simp only [@norm_sq_eq_re_inner ℂ] 
    exact congrArg Complex.re h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

private def finiteDiagonal (d : ι → ℝ) : EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S where
  toFun z := WithLp.toLp 2 (fun i : S => (d i : ℂ) * z i)
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' _ _ := by ext i; simp [mul_left_comm]

/-- The finite Hilbert-basis section of a real diagonal plus a bounded
operator, represented in the Euclidean norm on retained coefficients. -/
def diagonalPlusBoundedCompression (d : ι → ℝ) (W : H →L[ℂ] H) :
    EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S :=
  finiteDiagonal S d + (finiteAnalysis b S).comp (W.toLinearMap.comp (finiteSynthesis b S))

@[simp] private theorem diagonalPlusBoundedCompression_apply
    (d : ι → ℝ) (W : H →L[ℂ] H) (z : EuclideanSpace ℂ S) (i : S) :
    diagonalPlusBoundedCompression b S d W z i =
      (d i : ℂ) * z i + b.repr (W (finiteSynthesis b S z)) i := rfl

/-- A symmetric bounded perturbation gives symmetric finite sections. -/
theorem diagonalPlusBoundedCompression_symmetric
    (d : ι → ℝ) (W : H →L[ℂ] H) (hW : W.toLinearMap.IsSymmetric) :
    (diagonalPlusBoundedCompression b S d W).IsSymmetric := by
  intro x y
  simp only [diagonalPlusBoundedCompression,LinearMap.add_apply,LinearMap.comp_apply,
    inner_add_left,inner_add_right,inner_finiteAnalysis]
  rw [hW (finiteSynthesis b S x) (finiteSynthesis b S y)]
  rw [inner_finiteSynthesis]
  congr 1
  simp only [PiLp.inner_apply,finiteDiagonal,LinearMap.coe_mk,AddHom.coe_mk,
    RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem finiteCompression_residual_eq
    (d : ι → ℝ) (W : H →L[ℂ] H) (u : H) (E : ℝ)
    (hu : ∀ i, ((d i-E : ℝ) : ℂ) * b.repr u i + b.repr (W u) i = 0) :
    diagonalPlusBoundedCompression b S d W (finiteAnalysis b S u) -
        (E : ℂ) • finiteAnalysis b S u =
      finiteAnalysis b S (W (finiteSynthesis b S (finiteAnalysis b S u)-u)) := by
  ext i
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,diagonalPlusBoundedCompression_apply,
    finiteAnalysis_apply,map_sub]
  have h := hu i
  push_cast at h
  linear_combination h

/-- A true coefficient eigen-equation implies eventual open-window
incidence for any exhausting sequence of finite sections. -/
theorem eventually_finiteCompression_eigenvalue_of_coefficients
    (d : ι → ℝ) (W : H →L[ℂ] H) (hW : W.toLinearMap.IsSymmetric)
    (Sseq : ℕ → Finset ι) (hS : Tendsto Sseq atTop atTop)
    (u : H) (hu₀ : u ≠ 0) (E : ℝ)
    (hu : ∀ i, ((d i-E : ℝ) : ℂ) * b.repr u i + b.repr (W u) i = 0)
    {g : ℝ} (hg : 0 < g) : ∀ᶠ n in atTop,
      ∃ i, |(diagonalPlusBoundedCompression_symmetric b (Sseq n) d W hW).eigenvalues rfl i-E| < g := by
  have hsu : Tendsto (fun n => finiteSynthesis b (Sseq n) (finiteAnalysis b (Sseq n) u))
      atTop (𝓝 u) := by
    have hsums : Tendsto (fun T : Finset ι => ∑ i ∈ T, b.repr u i • b i) atTop (𝓝 u) :=
      b.hasSum_repr u
    simpa only [finiteSynthesis_finiteAnalysis,Function.comp_def] using hsums.comp hS
  have htail : Tendsto (fun n => ‖W (finiteSynthesis b (Sseq n)
      (finiteAnalysis b (Sseq n) u)-u)‖) atTop (𝓝 0) := by
    have hz : Tendsto (fun n => finiteSynthesis b (Sseq n) (finiteAnalysis b (Sseq n) u)-u)
        atTop (𝓝 0) := by simpa only [sub_self] using hsu.sub (tendsto_const_nhds (x := u))
    simpa only [Function.comp_def,map_zero,norm_zero] using
      (W.continuous.continuousAt.tendsto.comp hz).norm
  have hm : Tendsto (fun n => g*‖finiteAnalysis b (Sseq n) u‖) atTop (𝓝 (g*‖u‖)) := by
    simpa only [finiteSynthesis_norm] using tendsto_const_nhds.mul hsu.norm
  filter_upwards [htail.eventually_lt hm (mul_pos hg (norm_pos_iff.mpr hu₀))] with n hn
  apply exists_finite_eigenvalue_of_small_residual
    (diagonalPlusBoundedCompression b (Sseq n) d W)
    (diagonalPlusBoundedCompression_symmetric b (Sseq n) d W hW) E hg.le (finiteAnalysis b (Sseq n) u)
  rw [finiteCompression_residual_eq b (Sseq n) d W u E hu]
  exact (finiteAnalysis_norm_le b (Sseq n) _).trans_lt hn

/-- Any uniform finite-section bound for the open bad window transfers to
the actual incidence relation specified by the coefficient eigen-equation. -/
theorem measure_diagonalPlusBounded_bad_le_of_finiteSections
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (d : X → ι → ℝ) (W : X → H →L[ℂ] H) (hW : ∀ x, (W x).toLinearMap.IsSymmetric)
    (Sseq : ℕ → Finset ι) (hS : Tendsto Sseq atTop atTop) (E : ℝ) {g : ℝ}
    (C : ℝ≥0∞)
    (hF : ∀ n, μ {x | ∃ i, |(diagonalPlusBoundedCompression_symmetric
      b (Sseq n) (d x) (W x) (hW x)).eigenvalues rfl i-E| < g} ≤ C) :
    μ {x | ∃ F : ℝ, |F-E| < g ∧ ∃ u : H, u ≠ 0 ∧ ∀ i,
      ((d x i-F : ℝ) : ℂ) * b.repr u i + b.repr (W x u) i = 0} ≤ C := by
  apply measure_le_of_eventual_finite_incidence μ _ _ C _ hF
  rintro x ⟨F,hFE,u,hu,hcoeff⟩
  have hr : 0 < g-|F-E| := sub_pos.mpr hFE
  filter_upwards [eventually_finiteCompression_eigenvalue_of_coefficients b (d x) (W x)
    (hW x) Sseq hS u hu F hcoeff hr] with n hn
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,?_⟩
  let ell := (diagonalPlusBoundedCompression_symmetric b (Sseq n) (d x) (W x) (hW x)).eigenvalues rfl i
  change |ell-F| < g-|F-E| at hi
  change |ell-E| < g
  calc
    |ell-E| ≤ |ell-F| + |F-E| := by
      rw [show ell-E = (ell-F)+(F-E) by ring]
      exact abs_add_le _ _
    _ < g := by linarith

end PeriodicAcoustic.Class37

