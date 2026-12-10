import PeriodicAcoustic.AxialSlopeLimit
import PeriodicAcoustic.AxialSlopeSign

/-! Physical form version of the large-stiffness branch limit in Class 196. -/

open Set Filter
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic

/-- A normalized branch of the rescaled pencil `K + rH` with the
Hellmann–Feynman derivative has a finite limit in the axial Fourier spectrum.
The theorem assumes the branch and its differentiable lift as input data. -/
theorem rescaled_axial_branch_limit (A : Field) (hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic A a) (hW : ComplexCoercive W b)
    (k : Phase) (j : Fin 3) (energy : ℝ → ℝ) (u : ℝ → FormVector k)
    (hnorm : ∀ r ∈ Ioo (0 : ℝ) 1, ‖(u r).val‖ = 1)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ v : FormVector k, inner ℂ (v.grad j) ((u r).grad j) +
        (r : ℂ) * (weakForm A v (u r) + inner ℂ v.val (W (u r).val)) =
          (energy r : ℂ) * inner ℂ v.val (u r).val)
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt energy
      (weakForm A (u r) (u r) + inner ℂ (u r).val (W (u r).val)).re r) :
    ∃ L ∈ axialSquareValues (k j), Tendsto energy (𝓝[>] 0) (𝓝 L) := by
  let speed : ℝ → ℝ := fun r => (weakForm A (u r) (u r) + inner ℂ (u r).val (W (u r).val)).re
  have hp (r : ℝ) : 0 ≤ speed r := by
    let z := (formGraphEquiv k).symm (u r)
    have h := axialBackgroundOperator_coercive A hA W hell hW k z
    rw [inner_axialBackgroundOperator, Equiv.apply_symm_apply] at h
    exact (mul_nonneg (le_min ha.le hb.le) (sq_nonneg _)).trans h
  have henergy (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ energy r := by
    have h := congrArg Complex.re (heq r hr (u r))
    have hval : (inner ℂ (u r).val (u r).val).re = 1 := by
      change RCLike.re (inner ℂ (u r).val (u r).val) = 1
      rw [← norm_sq_eq_re_inner, hnorm r hr, one_pow]
    simp only [Complex.add_re, Complex.re_ofReal_mul, hval, mul_one] at h
    exact h ▸ add_nonneg (inner_self_nonneg (𝕜 := ℂ)) (mul_nonneg hr.1.le (hp r))
  obtain ⟨L, hL, _⟩ := exists_finite_right_limit_of_nonneg_derivative zero_lt_one hd henergy (fun r _ => hp r)
  refine ⟨L, limit_mem_of_local_slope_gap zero_lt_one hd hL ?_, hL⟩
  obtain ⟨C, hC, hsign⟩ := axial_physical_gap_sign_bound A hA W ha hb hell hW k j
  intro ℓ hℓ
  obtain ⟨δ, hδ, hgap⟩ := axialSquareValues_gap hℓ
  refine ⟨(δ / 2) / C, by positivity, δ / 2, by positivity, ?_⟩
  intro r hr hnear
  have hnear' : |energy r - ℓ| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hnear.1], by linarith [hnear.2]⟩
  have hg (n : Index) : δ / 2 ≤ |momentum k n j ^ 2 - energy r| := by
    have h₁ := hgap (momentum k n j ^ 2) (axialSquareValues_mem k j n)
    have h₂ := abs_sub_le (momentum k n j ^ 2) (energy r) ℓ
    linarith only [h₁, h₂, hnear']
  have hs := hsign r (energy r) (δ / 2) hr.1.le hg (u r) (hnorm r hr) (heq r hr)
  apply (div_le_iff₀ hC).mpr
  simpa only [speed, mul_right_comm r C] using hs

/-- The limiting values for the periodic and antiperiodic axial phases
are disjoint, so their rescaled branches cannot agree identically near zero. -/
theorem axial_branches_near_zero_distinct {f g : ℝ → ℝ} {L₀ L₁ : ℝ}
    (h₀ : L₀ ∈ axialSquareValues 0) (h₁ : L₁ ∈ axialSquareValues Real.pi)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 L₀)) (hg : Tendsto g (𝓝[>] 0) (𝓝 L₁)) :
    ¬ f =ᶠ[𝓝[>] 0] g := by
  intro h
  have hL := tendsto_nhds_unique (hf.congr' h) hg
  exact Set.disjoint_left.mp axialSquareValues_disjoint h₀ (hL.symm ▸ h₁)

end PeriodicAcoustic
