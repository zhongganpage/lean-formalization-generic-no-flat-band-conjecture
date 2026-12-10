import PeriodicAcoustic.CoordinateScalarConductivity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Normalization of an arbitrary target period matrix to unit marking. -/

noncomputable section

open Set
open scoped ContDiff Matrix

namespace PeriodicAcoustic

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ

/-- Constant principal matrix after identifying the target lattice Mℤ³ with ℤ³. -/
def normalizedTargetMatrix (M B : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  |M.det| • (M⁻¹ * B * M⁻¹ᵀ)

theorem normalizedTargetMatrix_symmetric (M B : Mat) (hB : ∀ i j, B i j = B j i) :
    ∀ i j, normalizedTargetMatrix M B i j = normalizedTargetMatrix M B j i := by
  have ht : Bᵀ = B := Matrix.ext fun i j => hB j i
  have hn : (normalizedTargetMatrix M B)ᵀ = normalizedTargetMatrix M B := by
    simp [normalizedTargetMatrix, Matrix.transpose_mul, ht, Matrix.mul_assoc]
  exact fun i j => (congrArg (fun X : Mat => X i j) hn).symm

private theorem quadratic_sum (B : Mat) (v : Phase) :
    ∑ i, ∑ j, B i j * (v i * v j) = v ⬝ᵥ (B *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem mulVec_energy_bound (M : Mat) (w : Phase) :
    ∑ i, (M *ᵥ w) i ^ 2 ≤ (∑ i, ∑ j, M i j ^ 2) * ∑ i, w i ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) w

/-- Positive definiteness transfers with an explicit ellipticity constant. -/
theorem normalizedTargetMatrix_elliptic (M B : Mat) (hM : M.det ≠ 0)
    (hB : ∀ i j, B i j = B j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic (constantTensor B hB).field a) :
    ∃ b > 0, RealElliptic
      (constantTensor (normalizedTargetMatrix M B) (normalizedTargetMatrix_symmetric M B hB)).field b := by
  let c := 1 + ∑ i, ∑ j, (Mᵀ i j) ^ 2
  have hnn : 0 ≤ ∑ i, ∑ j, (Mᵀ i j) ^ 2 := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 < c := add_pos_of_pos_of_nonneg zero_lt_one hnn
  have hd := abs_pos.mpr hM
  refine ⟨|M.det| * (a / c),mul_pos hd (div_pos ha hc),?_⟩
  intro x v
  let w := (M⁻¹)ᵀ *ᵥ v
  have hback : Mᵀ *ᵥ w = v := by
    rw [show Mᵀ *ᵥ w = (M⁻¹ * M)ᵀ *ᵥ v by rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]]
    rw [M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hM), Matrix.transpose_one, Matrix.one_mulVec]
  have hv := mulVec_energy_bound Mᵀ w
  rw [hback] at hv
  have hw : 0 ≤ ∑ i, w i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv' : ∑ i, v i ^ 2 ≤ c * ∑ i, w i ^ 2 := hv.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hw)
  have hratio : (a / c) * (∑ i, v i ^ 2) ≤ a * ∑ i, w i ^ 2 := by
    calc
      _ ≤ (a / c) * (c * ∑ i, w i ^ 2) := mul_le_mul_of_nonneg_left hv' (div_nonneg ha.le hc.le)
      _ = _ := by field_simp
  have he := hell x w
  change a * _ ≤ ∑ i, ∑ j, (constantTensor (fun i j => B i j) hB).field x i j * (w i * w j) at he
  change _ ≤ ∑ i, ∑ j, (constantTensor (fun i j => normalizedTargetMatrix M B i j) _).field
    x i j * (v i * v j)
  simp only [constantTensor_field] at he ⊢
  rw [quadratic_sum] at he ⊢
  have hquad : v ⬝ᵥ (normalizedTargetMatrix M B *ᵥ v) = |M.det| * (w ⬝ᵥ (B *ᵥ w)) := by
    unfold normalizedTargetMatrix
    rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rfl
  rw [hquad, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hratio.trans he) hd.le

private theorem normalize_marked_identity (M D C B : Mat) (hM : M.det ≠ 0) (s : ℝ)
    (h : |(M * D).det| • (s • B) = (M * D) * C * (M * D)ᵀ) :
    |D.det| • (s • normalizedTargetMatrix M B) = D * C * Dᵀ := by
  have hv : M⁻¹ * (M * D) = D := M.nonsing_inv_mul_cancel_left D (isUnit_iff_ne_zero.mpr hM)
  calc
    _ = (M⁻¹ * (|(M * D).det| • (s • B))) * (M⁻¹)ᵀ := by
      simp only [normalizedTargetMatrix, Matrix.mul_smul, Matrix.smul_mul, Matrix.det_mul,
        abs_mul, smul_smul]
      congr 1
      ring
    _ = (M⁻¹ * ((M * D) * C * (M * D)ᵀ)) * (M⁻¹)ᵀ := by rw [h]
    _ = (M⁻¹ * (M * D)) * C * (M⁻¹ * (M * D))ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hv]

theorem integer_translate_of_equal_projection {x y : Phase}
    (hxy : torusProjection x = torusProjection y) : ∃ n, x = latticeEmbedding n + y := by
  have h (i : Fin 3) : ∃ n : ℤ, (n : ℝ) = x i - y i := by
    have hcoe : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrFun hxy i
    simpa using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hcoe
  choose n hn using h
  exact ⟨n,funext fun i => by change x i = (n i : ℝ) + y i; rw [hn]; ring⟩

/-- A smooth equivariant map of real lifts has a smooth, torus-valued
periodic displacement representation. -/
theorem exists_displacement_of_equivariant (F : Phase → Phase) (hf : ContDiff ℝ ∞ F)
    (hq : LatticeEquivariant F) : ∃ χ, SmoothDisplacement χ ∧ displacementLift χ = F := by
  let rep := Function.surjInv torusProjection_quotient.surjective
  have hrep (z : Cell) : torusProjection (rep z) = z := Function.rightInverse_surjInv _ z
  let χ : Fin 3 → Cell → ℝ := fun i z => F (rep z) i - rep z i
  have he (i : Fin 3) : χ i ∘ torusProjection = fun y => F y i - y i := by
    funext y
    obtain ⟨n,hn⟩ := integer_translate_of_equal_projection (hrep (torusProjection y))
    change F (rep (torusProjection y)) i - rep (torusProjection y) i = _
    rw [hn, hq]
    simp only [Pi.add_apply]
    ring
  refine ⟨χ,fun i => ?_,?_⟩
  · rw [he]
    exact ((contDiff_apply ℝ ℝ i).comp hf).sub (contDiff_apply ℝ ℝ i)
  · funext y i
    change y i + (χ i ∘ torusProjection) y = F y i
    rw [he]
    dsimp
    ring

private def markingMap (M : Mat) : Phase →L[ℝ] Phase := M.toLin'.toContinuousLinearMap

/-- Smooth inverse Euclidean lifts with period matrix M automatically admit
the normalized smooth displacements used by the marked-coordinate theorem. -/
theorem marked_lift_decomposition (M : Mat) (hM : M.det ≠ 0) (F G : Phase → Phase)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hl : Function.LeftInverse G F)
    (hr : Function.RightInverse G F) (hq : ∀ n x, F (latticeEmbedding n + x) = M *ᵥ latticeEmbedding n + F x) :
    ∃ χ ψ, SmoothDisplacement χ ∧ SmoothDisplacement ψ ∧
      Function.LeftInverse (displacementLift ψ) (displacementLift χ) ∧
      Function.RightInverse (displacementLift ψ) (displacementLift χ) ∧
      (∀ y, F y = M *ᵥ displacementLift χ y) ∧ (∀ y, G (M *ᵥ y) = displacementLift ψ y) := by
  let P : Phase → Phase := fun x => M⁻¹ *ᵥ F x
  let Q : Phase → Phase := fun y => G (M *ᵥ y)
  have hP : ContDiff ℝ ∞ P := (markingMap M⁻¹).contDiff.comp hF
  have hQ : ContDiff ℝ ∞ Q := hG.comp (markingMap M).contDiff
  have hVM := M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hM)
  have hMV := M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hM)
  have hmark (y : Phase) : M *ᵥ P y = F y := by simp [P, hMV]
  have hleft (y : Phase) : Q (P y) = y := by change G (M *ᵥ P y) = y; rw [hmark, hl]
  have hright (y : Phase) : P (Q y) = y := by simp [P, Q, hr _, hVM]
  have hp : LatticeEquivariant P := by
    intro n x
    change M⁻¹ *ᵥ F (latticeEmbedding n + x) = _
    rw [hq, Matrix.mulVec_add, Matrix.mulVec_mulVec, hVM, Matrix.one_mulVec]
  have hi : Function.Injective P := Function.LeftInverse.injective hleft
  have hq' : LatticeEquivariant Q := by
    intro n x
    apply hi
    rw [hright, hp, hright]
  obtain ⟨χ,hχ,hc⟩ := exists_displacement_of_equivariant P hP hp
  obtain ⟨ψ,hψ,hd⟩ := exists_displacement_of_equivariant Q hQ hq'
  exact ⟨χ,ψ,hχ,hψ,hc ▸ hd ▸ hleft,hc ▸ hd ▸ hright,
    fun y => hc ▸ (hmark y).symm,fun y => hd ▸ rfl⟩

/-- General target marking. In lattice coordinates the map is x+χ, with
inverse y+ψ. Its actual lift into Euclidean target coordinates is M(x+χ).
The scalar f is written in the target lattice coordinates. -/
theorem scalar_in_marked_coordinates_omitted_in_open
    (M B : Mat) (hM : M.det ≠ 0) (hB : ∀ i j, B i j = B j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic (constantTensor B hB).field a)
    (χ ψ : Fin 3 → Cell → ℝ) (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ))
    (f : Cell → ℝ) (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hpos : ∀ x, 0 < f x)
    (A : Field) (htransform : ∀ x,
      let D : Mat := displacementMatrix χ x
      let C : Mat := A x
      |(M * D).det| • (f (displacementMap χ x)^2 • B) = (M * D) * C * (M * D)ᵀ)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) : ∃ k ∈ U, ¬ Present A k E := by
  obtain ⟨b,hb,he⟩ := normalizedTargetMatrix_elliptic M B hM hB a ha hell
  apply scalar_in_smooth_coordinates_omitted_in_open χ ψ hχ hψ hl hr (normalizedTargetMatrix M B)
    (normalizedTargetMatrix_symmetric M B hB) b hb he f hf hpos A _ E U ho hne
  intro x i j
  let D : Mat := displacementMatrix χ x
  let C : Mat := A x
  have h := normalize_marked_identity M D C B hM _ (htransform x)
  rw [Matrix.mul_assoc] at h
  have entry := congrArg (fun X : Mat => X i j) h
  change |D.det| * (normalizedTargetMatrix M B i j * f (displacementMap χ x)^2) =
    ∑ l, ∑ r, D i l * C l r * D j r
  calc
    _ = (|D.det| • (f (displacementMap χ x)^2 • normalizedTargetMatrix M B) : Mat) i j := by
      change _ = |D.det| * (_ * _)
      ring
    _ = _ := by
      refine entry.trans ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]

/-- Geometric Class 04 with all input data in Euclidean coordinates. The
target scalar p is smooth, strictly positive and periodic for the lattice
Mℤ³. The derivative is the actual derivative of F. -/
theorem scalar_in_euclidean_coordinates_omitted_in_open
    (M B : Mat) (hM : M.det ≠ 0) (hB : ∀ i j, B i j = B j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic (constantTensor B hB).field a)
    (F G : Phase → Phase) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hl : Function.LeftInverse G F) (hr : Function.RightInverse G F)
    (hq : ∀ n x, F (latticeEmbedding n + x) = M *ᵥ latticeEmbedding n + F x)
    (p : Phase → ℝ) (hp : ContDiff ℝ ∞ p) (hp0 : ∀ y, 0 < p y)
    (hper : ∀ n y, p (M *ᵥ latticeEmbedding n + y) = p y)
    (A : Field) (htransform : ∀ y,
      let D := (fderiv ℝ F y).toLinearMap.toMatrix'
      let C : Mat := A (torusProjection y)
      |D.det| • (p (F y) • B) = D * C * Dᵀ)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) : ∃ k ∈ U, ¬ Present A k E := by
  obtain ⟨χ,ψ,hχ,hψ,hl',hr',hF',_⟩ := marked_lift_decomposition M hM F G hF hG hl hr hq
  let rep := Function.surjInv torusProjection_quotient.surjective
  have hrep (z : Cell) : torusProjection (rep z) = z := Function.rightInverse_surjInv _ z
  let f : Cell → ℝ := fun z => Real.sqrt (p (M *ᵥ rep z))
  have hf (y : Phase) : f (torusProjection y) = Real.sqrt (p (M *ᵥ y)) := by
    obtain ⟨n,hn⟩ := integer_translate_of_equal_projection (hrep (torusProjection y))
    simp only [f, hn, Matrix.mulVec_add, hper]
  have hs : ContDiff ℝ ∞ (f ∘ torusProjection) := by
    rw [show f ∘ torusProjection = fun y => Real.sqrt (p (M *ᵥ y)) from funext hf]
    exact (hp.comp (markingMap M).contDiff).sqrt fun _ => (hp0 _).ne'
  let J (y : Phase) : Mat := displacementMatrix χ (torusProjection y)
  let C (y : Phase) : Mat := A (torusProjection y)
  have hderiv (y : Phase) : (fderiv ℝ F y).toLinearMap.toMatrix' = M * J y := by
    have he : F = (markingMap M) ∘ displacementLift χ := funext hF'
    have hd := (markingMap M).hasFDerivAt.comp y ((hχ.lift.differentiable (by simp) y).hasFDerivAt)
    rw [he, hd.fderiv]
    change (M.toLin'.comp (fderiv ℝ (displacementLift χ) y).toLinearMap).toMatrix' = _
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', hχ.deriv_toMatrix]
  apply scalar_in_marked_coordinates_omitted_in_open M B hM hB a ha hell χ ψ hχ hψ hl' hr' f hs
    (fun z => Real.sqrt_pos.mpr (hp0 _)) A _ E U ho hne
  intro x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  have hf2 : f (displacementMap χ (torusProjection y)) ^ 2 = p (F y) := by
    rw [← displacementLift_descends, hf, Real.sq_sqrt (hp0 _).le, ← hF']
  have hh := htransform y
  change |((fderiv ℝ F y).toLinearMap.toMatrix').det| • (p (F y) • B) =
    (fderiv ℝ F y).toLinearMap.toMatrix' * C y *
      (fderiv ℝ F y).toLinearMap.toMatrix'ᵀ at hh
  rw [hderiv] at hh
  simpa only [hf2] using hh

end PeriodicAcoustic
