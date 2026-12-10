import PeriodicAcoustic.Class214AnalyticPencil

/-! Differentiating the normalized branches in the original conductivity
paths. Hellmann–Feynman data are taken in the unscaled physical graph. -/

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class214

private theorem normalized_value_hasDerivAt {f : ℝ → ℝ} {r d : ℝ} (hr : 0 < r)
    (hf : HasDerivAt f d r⁻¹) :
    HasDerivAt (fun t : ℝ => t*f t⁻¹) (f r⁻¹-d/r) r := by
  have h := (hasDerivAt_id r).mul (hf.comp r (hasDerivAt_inv hr.ne'))
  change HasDerivAt (fun t : ℝ => t*f t⁻¹) (1*f r⁻¹+r*(d * -(r^2)⁻¹)) r at h
  convert h using 1
  field_simp
  ring

theorem normalizedPassiveScale_deriv_eq_original {q : ℕ} {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) :
    deriv (normalizedPassiveScale q γ) r =
      passiveScale q γ r⁻¹ - deriv (passiveScale q γ) r⁻¹/r := by
  have hf := (passiveScale_analyticAt q (show 0 < 1+γ*r⁻¹ by positivity)).differentiableAt.hasDerivAt
  have hh := normalized_value_hasDerivAt hr hf
  exact (hh.congr_of_eventuallyEq
    ((lt_mem_nhds hr).mono (fun _ ht => normalizedPassiveScale_eq_div q hγ ht))).deriv

theorem inverseTraceSubtraction_deriv_inv_eq {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    deriv (inverseTraceSubtraction a b) r⁻¹/r = r*(b^2*a^2/(a+b+a^2*r)^2) := by
  rw [(inverseTraceSubtraction_hasDerivAt ha hb (inv_nonneg.mpr hr.le)).deriv]
  have hne₁ : 0 < a+b+a^2*r := add_pos (add_pos ha hb) (mul_pos (sq_pos_of_pos ha) hr)
  have hne₂ : 0 < a^2+(a+b)*r⁻¹ :=
    add_pos (sq_pos_of_pos ha) (mul_pos (add_pos ha hb) (inv_pos.mpr hr))
  field_simp
  ring

private theorem inv_mem_path {I : Set ℝ} (hLarge : Ioi (1 : ℝ) ⊆ I)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : r⁻¹ ∈ I := by
  apply hLarge
  rw [mem_Ioi,lt_inv_comm₀ zero_lt_one hr.1,inv_one]
  exact hr.2

/-- Original-scale Hellmann–Feynman data on the physical determinant
family imply the normalized even/odd Fourier limit. -/
theorem determinant_original_branch_limit
    (A : Field) (hA : BoundedField A) (P : Fin 3 → Fin 3 → ℝ) (hP : ∀ i j, P i j = P j i)
    (W : CellL2 →L[ℂ] CellL2) (J : Finset (Fin 3)) (q : ℕ) (t : Fin 3) (k : Phase)
    {γ a b : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b)
    (hSupported : ∀ x i j, i ∉ J ∨ j ∉ J → A x i j = 0)
    (hEll : ∀ x (v : Fin 3 → ℝ), a * (∑ i ∈ J, v i ^ 2) ≤ ∑ i, ∑ j, A x i j * (v i * v j))
    (hPEll : RealElliptic (constantTensor P hP).field 0) (hW : ComplexCoercive W b)
    {I : Set ℝ} (hLarge : Ioi (1 : ℝ) ⊆ I) (energy : ℝ → ℝ) (u : ℝ → formGraph k)
    (hu : ∀ s ∈ I, ‖formGraphValue k (u s)‖ = 1)
    (heq : ∀ s ∈ I, ∀ v : formGraph k,
      weakForm (determinantField A P hP q γ t s) (formGraphEquiv k v) (formGraphEquiv k (u s)) +
        inner ℂ (formGraphValue k v) (W (formGraphValue k (u s))) =
          (energy s : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k (u s)))
    (hd : ∀ s ∈ I, HasDerivAt energy
      ((inner ℂ (formGraphGrad k t (u s)) (formGraphGrad k t (u s))).re +
        deriv (passiveScale q γ) s *
          (weakForm (constantTensor P hP).field (formGraphEquiv k (u s)) (formGraphEquiv k (u s))).re) s) :
    ∃ L ∈ axialSquareValues (k t), Tendsto (fun r => r*energy r⁻¹) (𝓝[>] 0) (𝓝 L) := by
  refine determinant_physical_branch_limit A hA P hP W J q t k hγ ha hb hSupported hEll hPEll hW
    (fun r => r*energy r⁻¹) (fun r => u r⁻¹) (fun r hr => hu _ (inv_mem_path hLarge hr)) ?_ ?_
  · intro r hr v
    simpa only [mul_comm r, mul_div_cancel_right₀ _ hr.1.ne'] using heq _ (inv_mem_path hLarge hr) v
  · intro r hr
    have hI := inv_mem_path hLarge hr
    let U := formGraphEquiv k (u r⁻¹)
    let V := formGraphValue k (u r⁻¹)
    let K := (inner ℂ (U.grad t) (U.grad t)).re
    let Aterm := (weakForm A U U + inner ℂ V (W V)).re
    let Pterm := (weakForm (constantTensor P hP).field U U).re
    have hval : (inner ℂ V V).re = 1 := by
      change RCLike.re (inner ℂ V V) = 1
      rw [← norm_sq_eq_re_inner,hu _ hI,one_pow]
    have hphys := heq _ hI (u r⁻¹)
    change weakForm (determinantField A P hP q γ t r⁻¹) U U + inner ℂ V (W V) =
      (energy r⁻¹ : ℂ)*inner ℂ V V at hphys
    rw [determinantField,affineField_weakForm _ _
      (affineField_bounded _ _ hA (axialStiffnessField_bounded t) _) (constantTensor P hP).boundedField,
      affineField_weakForm _ _ hA (axialStiffnessField_bounded t),weakForm_axialStiffnessField] at hphys
    have hReal := congrArg Complex.re hphys
    simp only [Complex.add_re,Complex.re_ofReal_mul,hval,mul_one] at hReal
    have hScalar : energy r⁻¹ = Aterm+r⁻¹*K+passiveScale q γ r⁻¹*Pterm := by
      dsimp [Aterm,K,Pterm]
      linarith only [hReal]
    have hNorm := normalized_value_hasDerivAt hr.1 (hd _ hI)
    change HasDerivAt (fun r => r*energy r⁻¹)
      (Aterm+deriv (normalizedPassiveScale q γ) r*Pterm) r
    rw [normalizedPassiveScale_deriv_eq_original hγ hr.1]
    convert hNorm using 1
    change Aterm + (passiveScale q γ r⁻¹ - deriv (passiveScale q γ) r⁻¹/r) * Pterm =
      energy r⁻¹ - (K+deriv (passiveScale q γ) r⁻¹*Pterm)/r
    rw [hScalar,div_eq_mul_inv,div_eq_mul_inv]
    ring

/-- Original-scale Hellmann–Feynman data on the physical inverse-trace
family imply the normalized even/odd Fourier limit. -/
theorem inverseTrace_original_branch_limit
    (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2)
    {a b ell w : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < ell) (hw : 0 < w)
    (t y : Fin 3) (k : Phase)
    (hFloor : RealElliptic (inverseTraceFloorField A a b y) ell) (hW : ComplexCoercive W w)
    {I : Set ℝ} (hLarge : Ioi (1 : ℝ) ⊆ I) (energy : ℝ → ℝ) (u : ℝ → formGraph k)
    (hu : ∀ s ∈ I, ‖formGraphValue k (u s)‖ = 1)
    (heq : ∀ s ∈ I, ∀ v : formGraph k,
      weakForm (inverseTraceField A a b t y s) (formGraphEquiv k v) (formGraphEquiv k (u s)) +
        inner ℂ (formGraphValue k v) (W (formGraphValue k (u s))) =
          (energy s : ℂ)*inner ℂ (formGraphValue k v) (formGraphValue k (u s)))
    (hd : ∀ s ∈ I, HasDerivAt energy
      ((inner ℂ (formGraphGrad k t (u s)) (formGraphGrad k t (u s))).re -
        deriv (inverseTraceSubtraction a b) s *
          (inner ℂ (formGraphGrad k y (u s)) (formGraphGrad k y (u s))).re) s) :
    ∃ L ∈ axialSquareValues (k t), Tendsto (fun r => r*energy r⁻¹) (𝓝[>] 0) (𝓝 L) := by
  refine inverseTrace_physical_branch_limit A hA W ha hb he hw t y k hFloor hW
    (fun r => r*energy r⁻¹) (fun r => u r⁻¹) (fun r hr => hu _ (inv_mem_path hLarge hr)) ?_ ?_
  · intro r hr v
    simpa only [mul_comm r,mul_div_cancel_right₀ _ hr.1.ne'] using heq _ (inv_mem_path hLarge hr) v
  · intro r hr
    have hI := inv_mem_path hLarge hr
    let U := formGraphEquiv k (u r⁻¹)
    let V := formGraphValue k (u r⁻¹)
    let K := (inner ℂ (U.grad t) (U.grad t)).re
    let D := (inner ℂ (U.grad y) (U.grad y)).re
    let H := (weakForm (inverseTraceFloorField A a b y) U U + inner ℂ V (W V)).re
    have hval : (inner ℂ V V).re = 1 := by
      change RCLike.re (inner ℂ V V) = 1
      rw [← norm_sq_eq_re_inner,hu _ hI,one_pow]
    have hphys := heq _ hI (u r⁻¹)
    change weakForm (inverseTraceField A a b t y r⁻¹) U U + inner ℂ V (W V) =
      (energy r⁻¹ : ℂ)*inner ℂ V V at hphys
    rw [inverseTraceField,affineField_weakForm _ _
      (affineField_bounded _ _ hA (axialStiffnessField_bounded t) _) (axialStiffnessField_bounded y),
      affineField_weakForm _ _ hA (axialStiffnessField_bounded t),
      weakForm_axialStiffnessField,weakForm_axialStiffnessField] at hphys
    have hReal := congrArg Complex.re hphys
    simp only [Complex.add_re,Complex.re_ofReal_mul,hval,mul_one] at hReal
    have hScalar : energy r⁻¹ = H+r⁻¹*K+inverseTraceRestoration a b r*D := by
      dsimp [H,K,D]
      rw [inverseTraceFloorField,affineField_weakForm _ _ hA (axialStiffnessField_bounded y),
        weakForm_axialStiffnessField]
      unfold inverseTraceRestoration
      simp only [Complex.add_re,Complex.re_ofReal_mul]
      linarith only [hReal]
    have hNorm := normalized_value_hasDerivAt hr.1 (hd _ hI)
    change HasDerivAt (fun r => r*energy r⁻¹)
      (H+(inverseTraceRestoration a b r+r*(b^2*a^2/(a+b+a^2*r)^2))*D) r
    rw [← inverseTraceSubtraction_deriv_inv_eq ha hb hr.1]
    convert hNorm using 1
    change H + (inverseTraceRestoration a b r + deriv (inverseTraceSubtraction a b) r⁻¹/r) * D =
      energy r⁻¹ - (K-deriv (inverseTraceSubtraction a b) r⁻¹*D)/r
    rw [hScalar,div_eq_mul_inv,div_eq_mul_inv]
    ring

end PeriodicAcoustic.Class214
