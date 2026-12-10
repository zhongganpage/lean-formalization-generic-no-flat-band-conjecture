import PeriodicAcoustic.AffineEigenDerivative
import PeriodicAcoustic.AffineRellichInputs
import PeriodicAcoustic.InertiaBracket
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Monotonicity of the normalized physical branches when the residual
is nonnegative, including the periodic branch at zero phase. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.S05

theorem affine_weak_eigenbranch_derivative (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B)
    (hAs : ∀ x i j, A x i j = A x j i) (hBs : ∀ x i j, B x i j = B x j i) (k : Phase)
    {u : ℝ → formGraph 0} {u' : formGraph 0} {energy : ℝ → ℝ} {t speed : ℝ}
    (hu : HasDerivAt u u' t) (henergy : HasDerivAt energy speed t)
    (heq : ∀ᶠ s in 𝓝 t, ∀ v : FormVector k,
      weakForm (affineField A B s) v (fibreChart k (u s)) =
        (energy s : ℂ) * inner ℂ v.val (fibreChart k (u s)).val)
    (hn : inner ℂ (fibreChart k (u t)).val (fibreChart k (u t)).val = 1) :
    speed = (weakForm B (fibreChart k (u t)) (fibreChart k (u t))).re := by
  let K := formPencil A hA 0 k
  let C := formPencil B hB 0 k
  let J := formGraphValue 0
  let M := J.adjoint.comp J
  have hK₀ (v w : formGraph 0) :
      inner ℂ v (K w) = weakForm A (fibreChart k v) (fibreChart k w) := by
    simp only [K,inner_formPencil_physical,Complex.ofReal_zero,zero_mul,sub_zero,chart_apply]
  have hC₀ (v w : formGraph 0) :
      inner ℂ v (C w) = weakForm B (fibreChart k v) (fibreChart k w) := by
    simp only [C,inner_formPencil_physical,Complex.ofReal_zero,zero_mul,sub_zero,chart_apply]
  have hM₀ (v w : formGraph 0) : inner ℂ v (M w) = inner ℂ (J v) (J w) :=
    J.adjoint_inner_right v (J w)
  have hM : M.toLinearMap.IsSymmetric := by
    intro v w
    change inner ℂ (M v) w = inner ℂ v (M w)
    rw [← inner_conj_symm (M v) w,hM₀,hM₀,inner_conj_symm]
  have hgraph : (fun s : ℝ => K (u s) + s • C (u s)) =ᶠ[𝓝 t]
      (fun s => energy s • M (u s)) := by
    filter_upwards [heq] with s hs
    apply ext_inner_left ℂ
    intro v
    have h := hs (fibreChart k v)
    rw [chart_value,chart_value,affineField_weakForm A B hA hB] at h
    rw [inner_add_right,RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.real_smul_eq_coe_smul (K := ℂ),inner_smul_right,inner_smul_right,hK₀,hC₀,hM₀]
    exact h
  have hn' : inner ℂ (u t) (M (u t)) = 1 := by
    simpa only [hM₀,J,chart_value] using hn
  exact (affine_eigenvalue_derivative K C M
    (Inertia.formPencil_symmetric A hA hAs 0 k) (Inertia.formPencil_symmetric B hB hBs 0 k)
    hM hu henergy hgraph hn').trans (congrArg Complex.re (hC₀ _ _))

/-- Any differentiable physical weak eigenbranch along a nonnegative affine
direction has nonnegative derivative, even at a collision. -/
theorem monotoneOn_weak_eigenbranch_of_nonneg (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B)
    (hAs : ∀ x i j, A x i j = A x j i) (hBs : ∀ x i j, B x i j = B x j i)
    (hB₀ : RealElliptic B 0) (k : Phase)
    {I : Set ℝ} (hI : Convex ℝ I) {u : ℝ → formGraph 0} {energy : ℝ → ℝ}
    (hc : ContinuousOn energy I)
    (hu : ∀ t ∈ interior I, DifferentiableAt ℝ u t)
    (he : ∀ t ∈ interior I, DifferentiableAt ℝ energy t)
    (heq : ∀ s ∈ I, ∀ v : FormVector k,
      weakForm (affineField A B s) v (fibreChart k (u s)) =
        (energy s : ℂ) * inner ℂ v.val (fibreChart k (u s)).val)
    (hn : ∀ t ∈ interior I,
      inner ℂ (fibreChart k (u t)).val (fibreChart k (u t)).val = 1) :
    MonotoneOn energy I := by
  apply monotoneOn_of_deriv_nonneg hI hc (fun t ht => (he t ht).differentiableWithinAt)
  intro t ht
  have hev : ∀ᶠ s in 𝓝 t, ∀ v : FormVector k,
      weakForm (affineField A B s) v (fibreChart k (u s)) =
        (energy s : ℂ) * inner ℂ v.val (fibreChart k (u s)).val := by
    have hmem : I ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
    filter_upwards [hmem] with s hs
    exact heq s hs
  rw [affine_weak_eigenbranch_derivative A B hA hB hAs hBs k
    (hu t ht).hasDerivAt (he t ht).hasDerivAt hev (hn t ht)]
  simpa only [zero_mul] using weakForm_floor hB hB₀ (fibreChart k (u t))

end PeriodicAcoustic.S05
