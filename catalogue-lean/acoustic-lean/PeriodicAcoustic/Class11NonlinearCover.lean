import PeriodicAcoustic.Class11Cover
import PeriodicAcoustic.Class577FlatCoordinates
import PeriodicAcoustic.MarkedCoordinates
import PeriodicAcoustic.PointwiseArrayEllipticity
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Smooth volume-preserving moving frames on finite marked covers. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped ContDiff BigOperators Matrix InnerProductSpace

namespace PeriodicAcoustic.Class11

attribute [local instance] circleHaarMeasureSpace

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ
local notation "IntMat" => Matrix (Fin 3) (Fin 3) ℤ

/-- The real lift of an integral period matrix. -/
def realCoverMarking (N : IntMat) : Mat := fun i j => (N i j : ℝ)

/-- The induced finite-cover map on the laboratory torus. -/
def markedCoverCell (N : IntMat) (x : Cell) : Cell := fun i => ∑ j, N i j • x j

theorem markedCoverCell_continuous (N : IntMat) : Continuous (markedCoverCell N) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun j _ => (continuous_zsmul (N i j)).comp (continuous_apply j)

theorem markedCoverCell_torusProjection (N : IntMat) (x : Phase) :
    markedCoverCell N (torusProjection x) = torusProjection (realCoverMarking N *ᵥ x) := by
  funext i
  change (∑ j, N i j • (x j : UnitAddCircle)) =
    (↑(∑ j, (N i j : ℝ)*x j) : UnitAddCircle)
  simp only [Fin.sum_univ_three, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]

private def coverMarkingChart (M : Mat) (hM : M.det ≠ 0) : EuclideanLinearChart :=
  letI : Invertible M.det := invertibleOfNonzero hM
  (M.toLinearEquiv' (M.invertibleOfDetInvertible)).toContinuousLinearEquiv

private theorem coverMarkingChart_apply (M : Mat) (hM : M.det ≠ 0) (x : Phase) :
    coverMarkingChart M hM x = M *ᵥ x := rfl

/-- Physical laboratory coefficient pulled back under the linear
identification of the enlarged marked lattice with the unit lattice. -/
def markedLaboratoryField (N : IntMat) (A : Field) : Field := fun x =>
  let M := realCoverMarking N
  M⁻¹ * Matrix.of (A (markedCoverCell N x)) * M⁻¹ᵀ

private theorem matrix_congruence_entries (D C : Mat) (i j : Fin 3) :
    (D * C * Dᵀ) i j = ∑ p, ∑ r, D i p * C p r * D j r := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]

private theorem matrix_uncancel_inverse (M Q : Mat) (hM : M.det ≠ 0) :
    M * (M⁻¹ * Q * M⁻¹ᵀ) * Mᵀ = Q := by
  calc
    _ = (M * M⁻¹) * Q * (M * M⁻¹)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Q := by rw [M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hM), Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one]

private theorem coverMarkingChart_conductivity (N : IntMat) (A : Field)
    (hM : (realCoverMarking N).det ≠ 0) :
    (coverMarkingChart (realCoverMarking N) hM).ConductivityRelation (markedLaboratoryField N A) A := by
  let M := realCoverMarking N
  intro x i j
  have hu (p : Fin 3) : coverMarkingChart M hM (coordinateUnit p) = fun i => M i p := by
    rw [coverMarkingChart_apply]
    exact Matrix.mulVec_single_one M p
  change A (torusProjection (coverMarkingChart M hM x)) i j =
    ∑ p, ∑ r, coverMarkingChart M hM (coordinateUnit p) i *
      markedLaboratoryField N A (torusProjection x) p r * coverMarkingChart M hM (coordinateUnit r) j
  rw [coverMarkingChart_apply, ← markedCoverCell_torusProjection]
  simp only [hu, ← matrix_congruence_entries, markedLaboratoryField]
  rw [matrix_uncancel_inverse _ _ hM]
  rfl

private theorem markedLaboratoryField_continuous (N : IntMat) (A : Field)
    (hA : ∀ i j, Continuous fun x => A x i j) :
    ∀ i j, Continuous fun x => markedLaboratoryField N A x i j := by
  intro i j
  simp only [markedLaboratoryField, matrix_congruence_entries]
  exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun r _ =>
    (continuous_const.mul ((hA p r).comp (markedCoverCell_continuous N))).mul continuous_const

private theorem quadratic_entries (B : Mat) (v : Phase) :
    ∑ i, ∑ j, B i j * (v i * v j) = v ⬝ᵥ (B *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem markedLaboratoryField_positive (N : IntMat) (A : Field)
    (hM : (realCoverMarking N).det ≠ 0) (hA : positiveField A) :
    positiveField (markedLaboratoryField N A) := by
  let M := realCoverMarking N
  intro x v hv
  let w := M⁻¹ᵀ *ᵥ v
  have hback : Mᵀ *ᵥ w = v := by
    rw [show Mᵀ *ᵥ w = (M⁻¹ * M)ᵀ *ᵥ v by rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]]
    rw [M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hM), Matrix.transpose_one, Matrix.one_mulVec]
  have hw : w ≠ 0 := by
    intro h
    exact hv (by simpa only [h, Matrix.mulVec_zero] using hback.symm)
  have hp := hA (markedCoverCell N x) w hw
  change 0 < ∑ i, ∑ j, Matrix.of (A (markedCoverCell N x)) i j * (w i*w j) at hp
  change 0 < ∑ i, ∑ j, Matrix.of (markedLaboratoryField N A x) i j * (v i*v j)
  rw [quadratic_entries (Matrix.of (A (markedCoverCell N x))) w] at hp
  rw [quadratic_entries (Matrix.of (markedLaboratoryField N A x)) v]
  change 0 < v ⬝ᵥ ((M⁻¹ * Matrix.of (A (markedCoverCell N x)) * M⁻¹ᵀ) *ᵥ v)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  exact hp

/-- Unit-Jacobian pullback carries both the principal form and the
ordinary L² inner product on every real Bloch fibre. -/
theorem unitJacobian_weakForm_and_mass {χ ψ : Fin 3 → Cell → ℝ}
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ))
    (hJac : ∀ x, displacementJacobian χ x = 1) {A B : Field}
    (hMatrix : ∀ x, let D := Matrix.of (displacementMatrix χ x)
      Matrix.of (B (displacementMap χ x)) = D * Matrix.of (A x) * Dᵀ)
    (k : Phase) :
    ∃ P : FibreCoordinatePullback (displacementMap χ) (displacementMatrix χ) k k,
      ConductivityChange (displacementMap χ) (displacementMatrix χ) A B (fun _ => 1) (fun _ => 1) ∧
      (∀ v u : formGraph k,
        weakForm A (formGraphEquiv k (P.map v)) (formGraphEquiv k (P.map u)) =
          weakForm B (formGraphEquiv k v) (formGraphEquiv k u)) ∧
      ∀ v u : formGraph k, inner ℂ (formGraphValue k (P.map v)) (formGraphValue k (P.map u)) =
        inner ℂ (formGraphValue k v) (formGraphValue k u) := by
  obtain ⟨P⟩ := Class577.smooth_unitJacobian_chart χ ψ hχ hψ hl hr hJac k
  have hChange : ConductivityChange (displacementMap χ) (displacementMatrix χ) A B
      (fun _ => 1) (fun _ => 1) := by
    refine ⟨fun g => ?_,Filter.Eventually.of_forall (fun _ => one_mul _),Filter.Eventually.of_forall ?_⟩
    · simpa only [hJac] using hχ.integral_substitution ⟨hl.injective,hr.surjective⟩ g
    · intro x i j
      rw [one_mul]
      let D := Matrix.of (displacementMatrix χ x)
      calc
        _ = Matrix.of (B (displacementMap χ x)) i j := rfl
        _ = (D * Matrix.of (A x) * Dᵀ) i j := congrArg (fun Q : Mat => Q i j) (hMatrix x)
        _ = _ := matrix_congruence_entries D (Matrix.of (A x)) i j
  refine ⟨P,hChange,hChange.weakForm_pullback P,fun v u => ?_⟩
  have hOne : BoundedPotential (fun _ => 1) := continuous_boundedPotential continuous_const
  rw [hChange.mass_pullback P hOne, inner_potentialOperator, L2.inner_def]
  simp only [Complex.ofReal_one, one_mul]

private theorem present_iff_nonzeroEigenspace (A : Field) (hA : BoundedField A) (k : Phase) (E : ℝ) :
    Present A k E ↔ ∃ u : Class577.eigenspace A hA k E, u ≠ 0 := by
  rw [present_iff_formPencil_kernel A hA E k]
  constructor
  · rintro ⟨u,hu,hker⟩
    exact ⟨⟨u,hker⟩,fun he => hu (congrArg Subtype.val he)⟩
  · rintro ⟨u,hu⟩
    exact ⟨u.val,fun he => hu (Subtype.ext he),u.property⟩

private theorem present_iff_of_unitJacobian {χ ψ : Fin 3 → Cell → ℝ}
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ))
    (hJac : ∀ x, displacementJacobian χ x = 1) {A B : Field}
    (hA : BoundedField A) (hB : BoundedField B)
    (hMatrix : ∀ x, let D := Matrix.of (displacementMatrix χ x)
      Matrix.of (B (displacementMap χ x)) = D * Matrix.of (A x) * Dᵀ)
    (k : Phase) (E : ℝ) : Present A k E ↔ Present B k E := by
  obtain ⟨P,hChart,_,_⟩ := unitJacobian_weakForm_and_mass hχ hψ hl hr hJac hMatrix k
  rw [present_iff_nonzeroEigenspace A hA k E,present_iff_nonzeroEigenspace B hB k E]
  let L := Class577.eigenspaceEquiv hChart hA hB E P
  exact ⟨fun ⟨u,hu⟩ => ⟨L.symm u,fun hz => hu (L.symm.injective (hz.trans L.symm.map_zero.symm))⟩,
    fun ⟨u,hu⟩ => ⟨L u,fun hz => hu (L.injective (hz.trans L.map_zero.symm))⟩⟩

private theorem normalized_moving_transport (N : IntMat) (hM : (realCoverMarking N).det ≠ 0)
    (F G : Phase → Phase) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hl : Function.LeftInverse G F) (hr : Function.RightInverse G F)
    (hPeriod : ∀ n x, F (latticeEmbedding n + x) = realCoverMarking N *ᵥ latticeEmbedding n + F x)
    (hVolume : ∀ x, |((fderiv ℝ F x).toLinearMap.toMatrix').det| = |(realCoverMarking N).det|)
    (A B : Field)
    (hTransform : ∀ x, let D := (fderiv ℝ F x).toLinearMap.toMatrix'
      Matrix.of (A (torusProjection (F x))) = D * Matrix.of (B (torusProjection x)) * Dᵀ)
    (hA : BoundedField (markedLaboratoryField N A)) (hB : BoundedField B) :
    ∀ k E, Present B k E ↔ Present (markedLaboratoryField N A) k E := by
  let M := realCoverMarking N
  obtain ⟨χ,ψ,hχ,hψ,hl',hr',hF',_⟩ := marked_lift_decomposition M hM F G hF hG hl hr hPeriod
  have hD (y : Phase) :
      (fderiv ℝ F y).toLinearMap.toMatrix' = M * Matrix.of (displacementMatrix χ (torusProjection y)) := by
    let L : Phase →L[ℝ] Phase := M.toLin'.toContinuousLinearMap
    have he : F = L ∘ displacementLift χ := funext hF'
    have hd := L.hasFDerivAt.comp y ((hχ.lift.differentiable (by simp) y).hasFDerivAt)
    rw [he, hd.fderiv]
    change (M.toLin'.comp (fderiv ℝ (displacementLift χ) y).toLinearMap).toMatrix' = _
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', hχ.deriv_toMatrix]
    rfl
  have hJac : ∀ x, displacementJacobian χ x = 1 := by
    intro x
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    have h := hVolume y
    rw [hD, Matrix.det_mul, abs_mul] at h
    rw [← hχ.abs_det y, ContinuousLinearMap.det, ← LinearMap.det_toMatrix', hχ.deriv_toMatrix]
    exact mul_left_cancel₀ (abs_pos.mpr hM).ne' (h.trans (mul_one _).symm)
  have hMove (x : Cell) : let D := Matrix.of (displacementMatrix χ x)
      Matrix.of (markedLaboratoryField N A (displacementMap χ x)) = D * Matrix.of (B x) * Dᵀ := by
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    have hT := hTransform y
    dsimp only at hT
    rw [hD] at hT
    unfold markedLaboratoryField
    rw [← displacementLift_descends, markedCoverCell_torusProjection, ← hF', hT]
    let D := Matrix.of (displacementMatrix χ (torusProjection y))
    change M⁻¹ * ((M*D) * Matrix.of (B (torusProjection y)) * (M*D)ᵀ) * M⁻¹ᵀ = _
    calc
      _ = (M⁻¹*(M*D)) * Matrix.of (B (torusProjection y)) * (M⁻¹*(M*D))ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [M.nonsing_inv_mul_cancel_left D (isUnit_iff_ne_zero.mpr hM)]
  exact present_iff_of_unitJacobian hχ hψ hl' hr' hJac hB hA hMove

/-- An arbitrary smooth volume-preserving moving frame with finite
integral return marking preserves the exact flat energies. The map
is written in normalized moving coordinates. Thus its physical
Jacobian in laboratory coordinates has absolute value |det N|. -/
theorem flat_iff_of_nonlinear_moving_cover (N : IntMat) (hM : (realCoverMarking N).det ≠ 0)
    (F G : Phase → Phase) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hl : Function.LeftInverse G F) (hr : Function.RightInverse G F)
    (hPeriod : ∀ n x, F (latticeEmbedding n + x) = realCoverMarking N *ᵥ latticeEmbedding n + F x)
    (hVolume : ∀ x, |((fderiv ℝ F x).toLinearMap.toMatrix').det| = |(realCoverMarking N).det|)
    (A B : Field) (hA : ∀ i j, Continuous fun x => A x i j) (hB : BoundedField B)
    (a : ℝ) (ha : 0 < a) (hAell : RealElliptic A a)
    (hTransform : ∀ x, let D := (fderiv ℝ F x).toLinearMap.toMatrix'
      Matrix.of (A (torusProjection (F x))) = D * Matrix.of (B (torusProjection x)) * Dᵀ)
    (E : ℝ) : Flat A E ↔ Flat B E := by
  have hAc := markedLaboratoryField_continuous N A hA
  have hAb := continuous_boundedField hAc
  obtain ⟨b,hb,hBell⟩ := (positiveField_iff_uniform hAc).mp
    (markedLaboratoryField_positive N A hM ((positiveField_iff_uniform hA).mpr ⟨a,ha,hAell⟩))
  have hlinear := EuclideanLinearChart.flat_iff_of_linear_cover (coverMarkingChart_conductivity N A hM)
    hAb (continuous_boundedField hA) b a hb ha hBell hAell E
  refine hlinear.symm.trans ?_
  exact forall_congr' fun k =>
    (normalized_moving_transport N hM F G hF hG hl hr hPeriod hVolume A B hTransform hAb hB k E).symm

/-- The reflection theorem is an explicit Class 03 input for the
transformed coefficient. It rules out flat energies in the physical
laboratory frame for every nonlinear moving frame as above. -/
theorem noFlatOn_of_nonlinear_moving_reflection (N : IntMat) (hM : (realCoverMarking N).det ≠ 0)
    (F G : Phase → Phase) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hl : Function.LeftInverse G F) (hr : Function.RightInverse G F)
    (hPeriod : ∀ n x, F (latticeEmbedding n + x) = realCoverMarking N *ᵥ latticeEmbedding n + F x)
    (hVolume : ∀ x, |((fderiv ℝ F x).toLinearMap.toMatrix').det| = |(realCoverMarking N).det|)
    (A B : Field) (hA : ∀ i j, Continuous fun x => A x i j) (hB : BoundedField B)
    (a : ℝ) (ha : 0 < a) (hAell : RealElliptic A a)
    (hTransform : ∀ x, let D := (fderiv ℝ F x).toLinearMap.toMatrix'
      Matrix.of (A (torusProjection (F x))) = D * Matrix.of (B (torusProjection x)) * Dᵀ)
    (hRef : ReflectionInvariant 0 B) (hClass03 : ReflectionInvariant 0 B → NoFlatOn B univ) :
    NoFlatOn A univ := by
  rw [noFlatOn_iff_not_flat]
  intro E hE hFlat
  exact (noFlatOn_iff_not_flat B univ).mp (hClass03 hRef) E hE
    ((flat_iff_of_nonlinear_moving_cover N hM F G hF hG hl hr hPeriod hVolume
      A B hA hB a ha hAell hTransform E).mp hFlat)

/-- The finite-Fourier half-shear example inherits the same Class 03
exclusion at every energy on the displayed elliptic parameter box. -/
theorem noFlatOn_laboratory_of_cover_reflection (ε δ c : ℝ)
    (hε : |ε| ≤ 1/2) (hδ : |δ| ≤ 1/2) (hc : |c| ≤ 1/2)
    (hClass03 : ReflectionInvariant 0 (reflectedCoverField ε δ c) →
      NoFlatOn (reflectedCoverField ε δ c) univ) :
    NoFlatOn (laboratoryTrigTensor ε δ c).field univ :=
  (noFlatOn_laboratory_iff_reflectedCover ε δ c hε hδ hc univ).mpr
    (hClass03 (reflectedCoverField_reflect ε δ c))


end PeriodicAcoustic.Class11
