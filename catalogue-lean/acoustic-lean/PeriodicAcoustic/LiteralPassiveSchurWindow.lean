import PeriodicAcoustic.PassiveSliceVariational
import PeriodicAcoustic.PassiveSolenoidalSchurWindow
import PeriodicAcoustic.PassiveRankOneWindow

/-! The variable Class 211 window applied to the literal Schur complement
of the original coefficient tensor. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus Set
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

abbrev ActiveCoordinate (P : Finset (Fin 3)) := {i : Fin 3 // i ∉ P}

private def activePassiveIndex (P : Finset (Fin 3)) : ActiveCoordinate P ⊕ PassiveCoordinate P ≃ Fin 3 :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ P))

@[simp] private theorem activePassiveIndex_inl (P : Finset (Fin 3)) (i : ActiveCoordinate P) :
    activePassiveIndex P (Sum.inl i) = i := rfl

@[simp] private theorem activePassiveIndex_inr (P : Finset (Fin 3)) (i : PassiveCoordinate P) :
    activePassiveIndex P (Sum.inr i) = i := rfl

def literalActiveBlock (A : Field) (P : Finset (Fin 3)) (x : Cell) :
    Matrix (ActiveCoordinate P) (ActiveCoordinate P) ℝ := fun i j => A x i j

def literalMixedBlock (A : Field) (P : Finset (Fin 3)) (x : Cell) :
    Matrix (PassiveCoordinate P) (ActiveCoordinate P) ℝ := fun i j => A x i j

def literalPassiveBlock (A : Field) (P : Finset (Fin 3)) (x : Cell) :
    Matrix (PassiveCoordinate P) (PassiveCoordinate P) ℝ := fun i j => A x i j

def literalPassiveSchur (A : Field) (P : Finset (Fin 3)) (x : Cell) :
    Matrix (PassiveCoordinate P) (PassiveCoordinate P) ℝ :=
  passiveSchurComplement (literalActiveBlock A P x) (literalMixedBlock A P x) (literalPassiveBlock A P x)

/-- The passive Schur matrix embedded in the ambient tensor by zero rows
and columns on the active coordinates. -/
def literalPassiveSchurField (A : Field) (P : Finset (Fin 3)) : Field := fun x i j =>
  if hi : i ∈ P then if hj : j ∈ P then literalPassiveSchur A P x ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

theorem literalPassiveSchurField_zero (A : Field) (P : Finset (Fin 3))
    (x : Cell) (i j : Fin 3) (h : i ∉ P ∨ j ∉ P) : literalPassiveSchurField A P x i j = 0 := by
  rcases h with h | h
  · simp [literalPassiveSchurField,h]
  · simp [literalPassiveSchurField,h]

private theorem literalActivePassiveBlock_eq (A : Field) (P : Finset (Fin 3))
    (hsym : ∀ x i j, A x i j = A x j i) (x : Cell) :
    (fun i j => A x (activePassiveIndex P i) (activePassiveIndex P j)) =
      Matrix.fromBlocks (literalActiveBlock A P x) (literalMixedBlock A P x)ᵀ
        (literalMixedBlock A P x) (literalPassiveBlock A P x) := by
  funext i j
  cases i <;> cases j <;> first | rfl | exact hsym _ _ _

private theorem literalPassiveSchurBlock_eq (A : Field) (P : Finset (Fin 3)) (x : Cell) :
    (fun i j => literalPassiveSchurField A P x (activePassiveIndex P i) (activePassiveIndex P j)) =
      Matrix.fromBlocks 0 0 0 (literalPassiveSchur A P x) := by
  funext i j
  cases i with
  | inl i => cases j <;> simp [literalPassiveSchurField,i.property,Matrix.fromBlocks]
  | inr i =>
    cases j with
    | inl j => simp [literalPassiveSchurField,i.property,j.property,Matrix.fromBlocks]
    | inr j => simp [literalPassiveSchurField,i.property,j.property,Matrix.fromBlocks]

private theorem literalActivePassive_floor (A : Field) (P : Finset (Fin 3))
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (hell : RealElliptic A a) (x : Cell)
    (z : ActiveCoordinate P ⊕ PassiveCoordinate P → ℝ) :
    a*(z ⬝ᵥ z) ≤ z ⬝ᵥ ((Matrix.fromBlocks (literalActiveBlock A P x) (literalMixedBlock A P x)ᵀ
      (literalMixedBlock A P x) (literalPassiveBlock A P x)) *ᵥ z) := by
  let e := activePassiveIndex P
  let v (i : Fin 3) := z (e.symm i)
  have hn : (z ⬝ᵥ z) = ∑ i, v i^2 := by
    apply Fintype.sum_equiv e
    intro i
    simp [v,pow_two]
  have hQ : z ⬝ᵥ ((Matrix.fromBlocks (literalActiveBlock A P x) (literalMixedBlock A P x)ᵀ
      (literalMixedBlock A P x) (literalPassiveBlock A P x)) *ᵥ z) = ∑ i, ∑ j, A x i j*(v i*v j) := by
    rw [← literalActivePassiveBlock_eq A P hsym x]
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
    apply Fintype.sum_equiv e
    intro i
    apply Fintype.sum_equiv e
    intro j
    simp only [v,e.symm_apply_apply]
    change z i*(A x (e i) (e j)*z j) = A x (e i) (e j)*(z i*z j)
    ring
  rw [hn,hQ]
  exact hell x v

private theorem literalActiveBlock_posDef (A : Field) (P : Finset (Fin 3))
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (x : Cell) :
    (literalActiveBlock A P x).PosDef := by
  apply activeBlock_posDef_of_full_floor (literalActiveBlock A P x) (literalMixedBlock A P x)
    (literalPassiveBlock A P x) _ ha (literalActivePassive_floor A P hsym hell x)
  ext i j
  exact hsym x j i

private theorem realMatrix_det_continuous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Cell → Matrix ι ι ℝ} (hM : ∀ i j, Continuous fun x => M x i j) : Continuous fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun i _ => hM _ _)

private theorem realMatrix_inverse_entry_continuous {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Cell → Matrix ι ι ℝ} (hM : ∀ i j, Continuous fun x => M x i j)
    (hdet : ∀ x, (M x).det ≠ 0) (i j : ι) : Continuous fun x => (M x)⁻¹ i j := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  apply ((realMatrix_det_continuous hM).inv₀ hdet).mul
  apply realMatrix_det_continuous
  intro k l
  by_cases h : k = j
  · simpa only [Matrix.updateRow_apply,h,ite_true] using (continuous_const : Continuous fun _ : Cell => (Pi.single i 1 : ι → ℝ) l)
  · simpa only [Matrix.updateRow_apply,ite_eq_right h] using hM k l

/-- Continuity of the literal padded Schur field follows from continuity
and uniform ellipticity of the original symmetric field. -/
theorem literalPassiveSchurField_continuous (A : Field) (P : Finset (Fin 3))
    (hA : ∀ i j, Continuous fun x => A x i j) (hsym : ∀ x i j, A x i j = A x j i)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (i j : Fin 3) :
    Continuous fun x => literalPassiveSchurField A P x i j := by
  have hinv (i' j' : ActiveCoordinate P) : Continuous fun x => (literalActiveBlock A P x)⁻¹ i' j' :=
    realMatrix_inverse_entry_continuous (M := literalActiveBlock A P) (fun i j => hA i j) (fun x => isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (literalActiveBlock_posDef A P hsym ha hell x).isUnit)) i' j'
  by_cases hi : i ∈ P
  · by_cases hj : j ∈ P
    · simp only [literalPassiveSchurField,dite_eq_left hi,dite_eq_left hj,literalPassiveSchur,
        passiveSchurComplement,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply]
      apply (hA i j).sub
      exact continuous_finsetSum (Finset.univ : Finset (ActiveCoordinate P)) fun k _ =>
        (continuous_finsetSum (Finset.univ : Finset (ActiveCoordinate P)) fun l _ =>
          (hA i l).mul (hinv l k)).mul (hA j k)
    · simp only [literalPassiveSchurField,dite_eq_left hi,dite_eq_right hj]
      exact continuous_const
  · simp only [literalPassiveSchurField,dite_eq_right hi]
    exact continuous_const

private theorem slice_pairing_equiv_quadratic {ι : Type*} [Fintype ι] (e : ι ≃ Fin 3)
    (A : Field) (x : Cell) (z : Fin 3 → ℂ) :
    realMatrixComplexQuadratic (fun i j => A x (e i) (e j)) (fun i => z (e i)) =
      (pairing A x z z).re := by
  unfold realMatrixComplexQuadratic pairing
  congr 1
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,Pi.star_apply,
    Complex.star_def,RCLike.inner_apply']
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv e
  intro j
  change conj (z (e i)) * (((A x (e i) (e j) : ℝ) : ℂ) * z (e j)) = _
  ring

private theorem paddedSchur_real_matrix {r p : Type*} [Fintype r] [Fintype p]
    (S : Matrix p p ℝ) (v : r → ℝ) (w : p → ℝ) :
    (v ⊕ᵥ w) ⬝ᵥ ((Matrix.fromBlocks 0 0 0 S) *ᵥ (v ⊕ᵥ w)) = w ⬝ᵥ (S *ᵥ w) := by
  simp only [Matrix.fromBlocks_mulVec,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
    Matrix.zero_mulVec,zero_add,sumElim_dotProduct_sumElim,dotProduct_zero]

private theorem paddedSchur_complex_matrix {r p : Type*} [Fintype r] [Fintype p]
    (S : Matrix p p ℝ) (v : r → ℂ) (w : p → ℂ) :
    realMatrixComplexQuadratic (Matrix.fromBlocks 0 0 0 S) (v ⊕ᵥ w) = realMatrixComplexQuadratic S w := by
  have hre : (fun i => ((v ⊕ᵥ w) i).re) = Sum.elim (fun i => (v i).re) (fun i => (w i).re) := by
    funext i
    cases i <;> rfl
  have him : (fun i => ((v ⊕ᵥ w) i).im) = Sum.elim (fun i => (v i).im) (fun i => (w i).im) := by
    funext i
    cases i <;> rfl
  rw [realMatrixComplexQuadratic_split,realMatrixComplexQuadratic_split,hre,him,
    paddedSchur_real_matrix,paddedSchur_real_matrix]

private theorem literalPassiveSchurField_quadratic (A : Field) (P : Finset (Fin 3))
    (x : Cell) (z : Fin 3 → ℂ) : (pairing (literalPassiveSchurField A P) x z z).re =
      realMatrixComplexQuadratic (literalPassiveSchur A P x) (fun i : PassiveCoordinate P => z i) := by
  rw [← slice_pairing_equiv_quadratic (activePassiveIndex P),literalPassiveSchurBlock_eq]
  have he : (fun i => z (activePassiveIndex P i)) =
      Sum.elim (fun i : ActiveCoordinate P => z i) (fun i : PassiveCoordinate P => z i) := by
    funext i
    cases i <;> rfl
  rw [he,paddedSchur_complex_matrix]

/-- The complex physical form of the literal padded Schur field is a
pointwise lower bound for the original form. -/
theorem literalPassiveSchurField_comparison (A : Field) (P : Finset (Fin 3))
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (x : Cell) (z : Fin 3 → ℂ) : (pairing (literalPassiveSchurField A P) x z z).re ≤ (pairing A x z z).re := by
  rw [literalPassiveSchurField_quadratic,← slice_pairing_equiv_quadratic (activePassiveIndex P),
    literalActivePassiveBlock_eq A P hsym]
  have he : (fun i => z (activePassiveIndex P i)) =
      Sum.elim (fun i : ActiveCoordinate P => z i) (fun i : PassiveCoordinate P => z i) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact complexSchur_quadratic_lower _ _ _ (literalActiveBlock_posDef A P hsym ha hell x) _ _

/-- The full ellipticity floor is inherited by the literal Schur form,
uniformly in the active point. -/
theorem literalPassiveSchurField_floor (A : Field) (P : Finset (Fin 3))
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (x : Cell) (z : Fin 3 → ℂ) : a*∑ i : PassiveCoordinate P, ‖z i‖^2 ≤
      (pairing (literalPassiveSchurField A P) x z z).re := by
  rw [literalPassiveSchurField_quadratic,realMatrixComplexQuadratic_split]
  have hfloor := passiveSchurComplement_floor (literalActiveBlock A P x) (literalMixedBlock A P x)
    (literalPassiveBlock A P x) (literalActiveBlock_posDef A P hsym ha hell x) ha.le
    (literalActivePassive_floor A P hsym hell x)
  have hr := hfloor (fun i => (z i).re)
  have hi := hfloor (fun i => (z i).im)
  have hnorm (ζ : ℂ) : ‖ζ‖^2 = ζ.re*ζ.re+ζ.im*ζ.im := by
    rw [Complex.sq_norm,Complex.normSq_apply]
  simpa only [literalPassiveSchur,dotProduct,hnorm,Finset.sum_add_distrib,mul_add] using add_le_add hr hi

/-- The actual variable passive Schur threshold for a finite Fourier tensor. -/
def literalPassiveSchurRayleighFloor (A : Field) (P : Finset (Fin 3)) : ActiveCell P → ℝ :=
  passiveRayleighFloor P (literalPassiveSchurField A P)

/-- The literal Schur threshold is computed on the full physical mean-zero
passive Sobolev form domain. -/
theorem TrigTensor.literalPassiveSchurRayleighFloor_variational (A : TrigTensor) {P : Finset (Fin 3)}
    (hP : P.Nonempty) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A.field a) (t : ActiveCell P) :
    literalPassiveSchurRayleighFloor A.field P t =
      sInf (passiveSobolevRayleighSet P (literalPassiveSchurField A.field P) t) :=
  passiveRayleighFloor_eq_sInf_sobolev hP
    (literalPassiveSchurField_continuous A.field P A.field_continuous A.field_symmetric ha hell)
    (fun x z => (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (literalPassiveSchurField_floor A.field P A.field_symmetric ha hell x z))
    (literalPassiveSchurField_zero A.field P) t

/-- The full weighted fibre reduces to the active restriction below any
almost-everywhere floor of `(ν+V)/ρ`, with ν the literal passive Schur
Rayleigh threshold. All real energies satisfying the strict inequality are
allowed. -/
theorem TrigTensor.presentWithPotentialAndMass_iff_active_of_literalSchur_ratio
    {A : TrigTensor} {P : Finset (Fin 3)} (hsol : A.PassiveSolenoidalData P) (hP : P.Nonempty)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A.field a) {k : Phase} (hk : ∀ j ∈ P, k j = 0)
    (V ρ : Cell → ℝ) (hV : BoundedPotential V) (hρ : BoundedPotential ρ)
    (hVi : PassiveInvariantScalar P V) (hρi : PassiveInvariantScalar P ρ)
    {ρ₀ r E : ℝ} (hρ₀ : 0 < ρ₀) (hρfloor : ∀ᵐ x ∂(volume : Measure Cell), ρ₀ ≤ ρ x)
    (hE : E < r) (hratio : ∀ᵐ x ∂(volume : Measure Cell),
      r ≤ (passiveSliceLift P (literalPassiveSchurRayleighFloor A.field P) x+V x)/ρ x) :
    PresentWithPotentialAndMass A.field (potentialOperator V hV) (potentialOperator ρ hρ) k E ↔
      PresentOnPassiveMean A.field (potentialOperator V hV) (potentialOperator ρ hρ) P k E := by
  let C := literalPassiveSchurField A.field P
  have hC := literalPassiveSchurField_continuous A.field P A.field_continuous A.field_symmetric ha hell
  have hpos (x : Cell) (z : Fin 3 → ℂ) : 0 ≤ (pairing C x z z).re :=
    (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (literalPassiveSchurField_floor A.field P A.field_symmetric ha hell x z)
  obtain ⟨δ,hδ,hgap⟩ := passiveSlice_weighted_gap_of_ratio hE hρ₀ hρfloor hratio
  exact A.presentWithPotentialAndMass_iff_passiveMean_of_slice_floor hsol hk C (continuous_boundedField hC)
    (Eventually.of_forall (literalPassiveSchurField_comparison A.field P A.field_symmetric ha hell))
    (literalPassiveSchurRayleighFloor A.field P) (passiveRayleighFloor_boundedPotential hP hC hpos)
    (passiveSlicePoincare_passiveRayleighFloor hpos (literalPassiveSchurField_zero A.field P) hk)
    V ρ hV hρ hVi hρi hδ hgap

/-- An active phase exclusion below the variable Schur ratio is a full
weighted phase exclusion at the same energy. -/
theorem TrigTensor.noFlatOn_weighted_literalPassiveSchur_window
    {A : TrigTensor} {P : Finset (Fin 3)} (hsol : A.PassiveSolenoidalData P) (hP : P.Nonempty)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A.field a)
    (V ρ : Cell → ℝ) (hV : BoundedPotential V) (hρ : BoundedPotential ρ)
    (hVi : PassiveInvariantScalar P V) (hρi : PassiveInvariantScalar P ρ)
    {ρ₀ r : ℝ} (hρ₀ : 0 < ρ₀) (hρfloor : ∀ᵐ x ∂(volume : Measure Cell), ρ₀ ≤ ρ x)
    (hratio : ∀ᵐ x ∂(volume : Measure Cell), r ≤ (passiveSliceLift P (literalPassiveSchurRayleighFloor A.field P) x+V x)/ρ x)
    (hactive : ∀ E < r, ∃ k : Phase, (∀ j ∈ P, k j = 0) ∧
      ¬ PresentOnPassiveMean A.field (potentialOperator V hV) (potentialOperator ρ hρ) P k E) :
    ∀ E < r, ∃ k : Phase, (∀ j ∈ P, k j = 0) ∧
      ¬ PresentWithPotentialAndMass A.field (potentialOperator V hV) (potentialOperator ρ hρ) k E := by
  intro E hE
  obtain ⟨k,hk,hnot⟩ := hactive E hE
  exact ⟨k,hk,fun h => hnot ((A.presentWithPotentialAndMass_iff_active_of_literalSchur_ratio hsol hP
    ha hell hk V ρ hV hρ hVi hρi hρ₀ hρfloor hE hratio).mp h)⟩

/-- The variable passive Schur window has automatic active phase
exclusion in rank one. -/
theorem TrigTensor.noFlatOn_rankOne_literalPassiveSchur_window
    {A : TrigTensor} {j : Fin 3} (hsol : A.PassiveSolenoidalData (passiveExcept j))
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A.field a)
    (V ρ : Cell → ℝ) (hV : BoundedPotential V) (hρ : BoundedPotential ρ)
    (hVi : PassiveInvariantScalar (passiveExcept j) V) (hρi : PassiveInvariantScalar (passiveExcept j) ρ)
    {ρ₀ r : ℝ} (hρ₀ : 0 < ρ₀) (hρfloor : ∀ᵐ x ∂(volume : Measure Cell), ρ₀ ≤ ρ x)
    (hratio : ∀ᵐ x ∂(volume : Measure Cell),
      r ≤ (passiveSliceLift (passiveExcept j) (literalPassiveSchurRayleighFloor A.field (passiveExcept j)) x+V x)/ρ x) :
    ∀ E < r, ∃ k : Phase, (∀ i ∈ passiveExcept j, k i = 0) ∧
      ¬ PresentWithPotentialAndMass A.field (potentialOperator V hV) (potentialOperator ρ hρ) k E := by
  have hP : (passiveExcept j).Nonempty := by fin_cases j <;> decide
  have hpos (x : Cell) : 0 < A.field x j j :=
    (literalActiveBlock_posDef A.field (passiveExcept j) A.field_symmetric ha hell x).diag_pos
      (i := ⟨j,by simp⟩)
  exact A.noFlatOn_weighted_literalPassiveSchur_window hsol hP ha hell V ρ hV hρ hVi hρi hρ₀ hρfloor hratio
    (fun E _ => A.rankOne_active_physical_omission hsol hpos V ρ hV hρ hVi hρi E)

end PeriodicAcoustic
