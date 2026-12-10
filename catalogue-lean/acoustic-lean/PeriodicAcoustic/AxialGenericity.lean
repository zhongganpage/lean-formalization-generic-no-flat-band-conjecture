import PeriodicAcoustic.AffineEigenDerivative
import PeriodicAcoustic.AffineRellichInputs
import PeriodicAcoustic.AxialBranchLimit
import PeriodicAcoustic.GenericAnchor
import PeriodicAcoustic.InertiaBracket

/-! Class 196 given analytic eigenvalue lists and differentiable normalized
eigenvectors. The large-stiffness spectral separation is proved from the
physical weak equation. -/

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

def rescaledAxialEnergy (energy : ℝ → ℝ) (r : ℝ) : ℝ := r * (energy r⁻¹ + 1)

/-- Eigenvectors along the large positive part of the axial path, expressed
as differentiable curves in a single periodic graph norm. -/
structure AxialBranchLift (A : Field) (k : Phase) (j : Fin 3) (energy : ℝ → ℝ) where
  state : ℝ → formGraph k
  differentiable : ∀ r ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ state r
  normalized : ∀ r ∈ Ioo (0 : ℝ) 1, ‖formGraphValue k (state r)‖ = 1
  equation : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ v : FormVector k,
    weakForm (affineField A (axialStiffnessField j) r⁻¹) v (formGraphEquiv k (state r)) =
      (energy r⁻¹ : ℂ) * inner ℂ v.val (formGraphValue k (state r))

private theorem rescaledAxial_form_equation (A : Field) (hA : BoundedField A) (k : Phase) (j : Fin 3)
    (energy : ℝ → ℝ) (U : AxialBranchLift A k j energy) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (v : FormVector k) :
    let u := formGraphEquiv k (U.state r)
    inner ℂ (v.grad j) (u.grad j) + (r : ℂ) * (weakForm A v u + inner ℂ v.val u.val) =
      (rescaledAxialEnergy energy r : ℂ) * inner ℂ v.val u.val := by
  dsimp only
  let u := formGraphEquiv k (U.state r)
  have he := U.equation r hr v
  rw [affineField_weakForm _ _ hA (axialStiffnessField_bounded j), weakForm_axialStiffnessField] at he
  have hinv : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hr.1.ne'
  change weakForm A v u + ((r⁻¹ : ℝ) : ℂ) * inner ℂ (v.grad j) (u.grad j) =
    (energy r⁻¹ : ℂ) * inner ℂ v.val u.val at he
  change inner ℂ (v.grad j) (u.grad j) + (r : ℂ) * (weakForm A v u + inner ℂ v.val u.val) =
      (rescaledAxialEnergy energy r : ℂ) * inner ℂ v.val u.val
  calc
    _ = (r : ℂ) * (weakForm A v u + ((r⁻¹ : ℝ) : ℂ) * inner ℂ (v.grad j) (u.grad j)) +
        (r : ℂ) * inner ℂ v.val u.val := by
      simp only [mul_add, ← mul_assoc, hinv, one_mul]
      ring
    _ = _ := by rw [he]; simp only [rescaledAxialEnergy, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]; ring

private theorem rescaledAxial_hasDerivAt (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (j : Fin 3)
    (energy : ℝ → ℝ) (U : AxialBranchLift A k j energy)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (he : DifferentiableAt ℝ energy r⁻¹) :
    HasDerivAt (rescaledAxialEnergy energy)
      (weakForm A (formGraphEquiv k (U.state r)) (formGraphEquiv k (U.state r)) +
        inner ℂ (formGraphValue k (U.state r)) (formGraphValue k (U.state r))).re r := by
  let D := formGraphGrad k j
  let V := formGraphValue k
  let K := D.adjoint.comp D
  let H := axialBackgroundOperator A hA (ContinuousLinearMap.id ℂ CellL2) k
  let M := V.adjoint.comp V
  have hinnerH (x y : formGraph k) : inner ℂ x (H y) =
      weakForm A (formGraphEquiv k x) (formGraphEquiv k y) + inner ℂ (V x) (V y) :=
    inner_axialBackgroundOperator A hA (ContinuousLinearMap.id ℂ CellL2) k x y
  have hsK : K.toLinearMap.IsSymmetric := by
    intro x y
    exact (D.adjoint_inner_left y (D x)).trans (D.adjoint_inner_right x (D y)).symm
  have hsM : M.toLinearMap.IsSymmetric := by
    intro x y
    exact (V.adjoint_inner_left y (V x)).trans (V.adjoint_inner_right x (V y)).symm
  have hsH : H.toLinearMap.IsSymmetric := by
    intro x y
    change inner ℂ (H x) y = inner ℂ x (H y)
    rw [← inner_conj_symm (H x) y, hinnerH, hinnerH, map_add, Inertia.weakForm_conjugate hs, inner_conj_symm]
  have eq : (fun t : ℝ => K (U.state t) + t • H (U.state t)) =ᶠ[𝓝 r]
      (fun t => rescaledAxialEnergy energy t • M (U.state t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    apply ext_inner_left ℂ
    intro v
    have hw := rescaledAxial_form_equation A hA k j energy U ht (formGraphEquiv k v)
    rw [inner_add_right, RCLike.real_smul_eq_coe_smul (K := ℂ) t, inner_smul_right, hinnerH,
      RCLike.real_smul_eq_coe_smul (K := ℂ) (rescaledAxialEnergy energy t), inner_smul_right]
    change inner ℂ v (D.adjoint (D (U.state t))) + _ =
      _ * inner ℂ v (V.adjoint (V (U.state t)))
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    exact hw
  have hdiff : DifferentiableAt ℝ (rescaledAxialEnergy energy) r := by
    exact differentiableAt_id.mul ((he.comp r (differentiableAt_inv hr.1.ne')).add (differentiableAt_const (1 : ℝ)))
  have hn : inner ℂ (U.state r) (M (U.state r)) = 1 := by
    change inner ℂ (U.state r) (V.adjoint (V (U.state r))) = 1
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    change (↑‖formGraphValue k (U.state r)‖ : ℂ) ^ 2 = 1
    simp only [U.normalized r hr, Complex.ofReal_one, one_pow]
  have hd := hdiff.hasDerivAt
  have hslope := affine_eigenvalue_derivative K H M hsK hsH hsM (U.differentiable r hr).hasDerivAt hd eq hn
  rwa [hslope, hinnerH] at hd

/-- Each differentiably lifted physical eigenbranch has an axial slope limit. -/
theorem AxialBranchLift.exists_axialSlope (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (k : Phase) (j : Fin 3) (energy : ℝ → ℝ) (U : AxialBranchLift A k j energy)
    (hd : ∀ s > 1, DifferentiableAt ℝ energy s) :
    ∃ L ∈ axialSquareValues (k j), Tendsto (rescaledAxialEnergy energy) (𝓝[>] 0) (𝓝 L) := by
  let W := ContinuousLinearMap.id ℂ CellL2
  have hW : ComplexCoercive W 1 := by
    intro v
    change 1 * ‖v‖ ^ 2 ≤ RCLike.re (inner ℂ v v)
    rw [one_mul, norm_sq_eq_re_inner (𝕜 := ℂ)]
  apply rescaled_axial_branch_limit A hA W ha zero_lt_one hell hW k j (rescaledAxialEnergy energy)
    (fun r => formGraphEquiv k (U.state r)) U.normalized
  · intro r hr v
    exact rescaledAxial_form_equation A hA k j energy U hr v
  · intro r hr
    apply rescaledAxial_hasDerivAt A hA hs k j energy U hr
    apply hd
    change 1 < r⁻¹
    rw [lt_inv_comm₀ zero_lt_one hr.1, inv_one]
    exact hr.2

/-- Countable exceptional amplitudes for the single-entry perturbation,
given analytic lists and normalized differentiable eigenbranch lifts. -/
theorem axialAdjustment_collisionParameters_countable (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {I : Set ℝ} (hI : IsPreconnected I) (hlarge : Ioi (1 : ℝ) ⊆ I) (j : Fin 3)
    (L : AnalyticFibreList (affineField A (axialStiffnessField j)) I 0)
    (R : AnalyticFibreList (affineField A (axialStiffnessField j)) I (Function.update 0 j Real.pi))
    (liftL : ∀ i, AxialBranchLift A 0 j (L.branch i))
    (liftR : ∀ i, AxialBranchLift A (Function.update 0 j Real.pi) j (R.branch i)) :
    {s ∈ I | ¬ SeparatedFibres (affineField A (axialStiffnessField j) s) 0 (Function.update 0 j Real.pi)}.Countable := by
  apply collisionParameters_countable_of_pairwise hI L R
  intro n m
  obtain ⟨u, hu, hLu⟩ := (liftL n).exists_axialSlope A hA hs ha hell 0 j _
    (fun s hs => (L.analytic n s (hlarge hs)).differentiableAt)
  obtain ⟨v, hv, hRv⟩ := (liftR m).exists_axialSlope A hA hs ha hell _ j _
    (fun s hs => (R.analytic m s (hlarge hs)).differentiableAt)
  by_contra! hn
  apply axial_branches_near_zero_distinct (by simpa using hu) (by simpa using hv) hLu hRv
  have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [hb] with r hr
  have hi : 1 < r⁻¹ := by rw [lt_inv_comm₀ zero_lt_one hr.1, inv_one]; exact hr.2
  simp only [rescaledAxialEnergy, hn _ (hlarge hi)]

/-- Every flat level along the one-entry path produces a two-fibre collision. -/
theorem axialAdjustment_flatParameters_countable (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {I : Set ℝ} (hI : IsPreconnected I) (hlarge : Ioi (1 : ℝ) ⊆ I) (j : Fin 3)
    (L : AnalyticFibreList (affineField A (axialStiffnessField j)) I 0)
    (R : AnalyticFibreList (affineField A (axialStiffnessField j)) I (Function.update 0 j Real.pi))
    (liftL : ∀ i, AxialBranchLift A 0 j (L.branch i))
    (liftR : ∀ i, AxialBranchLift A (Function.update 0 j Real.pi) j (R.branch i)) :
    {s ∈ I | ∃ E, Flat (affineField A (axialStiffnessField j) s) E}.Countable := by
  apply (axialAdjustment_collisionParameters_countable A hA hs ha hell hI hlarge j L R liftL liftR).mono
  rintro s ⟨hsI, E, he⟩
  exact ⟨hsI, fun h => h E ⟨he _, he _⟩⟩

end PeriodicAcoustic
