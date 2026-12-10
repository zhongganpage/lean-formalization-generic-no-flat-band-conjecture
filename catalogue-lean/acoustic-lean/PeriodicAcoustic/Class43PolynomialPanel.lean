import PeriodicAcoustic.Class43FiniteNeumannPaths
import PeriodicAcoustic.FiniteFourierArrays
import Mathlib.Algebra.MvPolynomial.Eval

/-! Polynomial evaluation of the finite-section Class 43 determinant. -/

noncomputable section

open UnitAddTorus ContinuousLinearMap
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

section PolynomialMatrix

variable {ι I J : Type*} [Fintype ι]

/-- Affine matrix entries over a fixed finite collection of material and
energy variables. -/
def affineMatrixPolynomial (M₀ : Matrix I J ℂ) (M : ι → Matrix I J ℂ) : Matrix I J (MvPolynomial ι ℂ) :=
  fun i j => MvPolynomial.C (M₀ i j) + ∑ x, MvPolynomial.X x * MvPolynomial.C (M x i j)

theorem affineMatrixPolynomial_eval (v : ι → ℂ) (M₀ : Matrix I J ℂ) (M : ι → Matrix I J ℂ) :
    (affineMatrixPolynomial M₀ M).map (MvPolynomial.eval v) = M₀ + ∑ x, v x • M x := by
  ext i j
  simp [affineMatrixPolynomial,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The finite Schur expression using the geometric sum through degree
`m`. The step matrix already includes the relaxation factor. -/
def finiteNeumannSchur {R : Type*} [CommRing R] (A : Matrix I I R) (B : Matrix I J R)
    (C : Matrix J I R) (D : Matrix J J R) (η : R) (m : ℕ) : Matrix I I R :=
  A - η • (B * (∑ j ∈ Finset.range (m+1), D^j) * C)

omit [Fintype ι] in
theorem finiteNeumannSchur_eval (v : ι → ℂ) (A : Matrix I I (MvPolynomial ι ℂ))
    (B : Matrix I J (MvPolynomial ι ℂ)) (C : Matrix J I (MvPolynomial ι ℂ))
    (D : Matrix J J (MvPolynomial ι ℂ)) (η : ℂ) (m : ℕ) :
    MvPolynomial.eval v (finiteNeumannSchur A B C D (MvPolynomial.C η) m).det =
      (finiteNeumannSchur (A.map (MvPolynomial.eval v)) (B.map (MvPolynomial.eval v))
        (C.map (MvPolynomial.eval v)) (D.map (MvPolynomial.eval v)) η m).det := by
  let f := MvPolynomial.eval v
  rw [show MvPolynomial.eval v = f from rfl, f.map_det]
  congr 1
  have hsum : (∑ j ∈ Finset.range (m+1), D^j).map f =
      ∑ j ∈ Finset.range (m+1), (D.map f)^j := by
    ext i l
    simp only [Matrix.map_apply,Matrix.sum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ((D^j).map f) i l = _
    rw [Matrix.map_pow]
  unfold finiteNeumannSchur
  change (A - MvPolynomial.C η • (B * (∑ j ∈ Finset.range (m+1), D^j) * C)).map f = _
  rw [Matrix.map_sub _ f.map_sub,Matrix.map_smul' _ _ _ f.map_mul,Matrix.map_mul,Matrix.map_mul,hsum]
  simp [f]

end PolynomialMatrix

abbrev PolynomialGraphEnd := formGraph 0 →L[ℂ] formGraph 0

private def enterExterior (S G : Finset Index) : lowGraph 0 G →L[ℂ] exteriorGraph 0 S :=
  (exteriorGraph 0 S).orthogonalProjectionOnto.comp (lowGraph 0 G).subtypeL

private def returnToSection (S G : Finset Index) : exteriorGraph 0 S →L[ℂ] lowGraph 0 G :=
  (lowGraph 0 G).orthogonalProjectionOnto.comp (exteriorGraph 0 S).subtypeL

private theorem enterExterior_returnToSection (S G : Finset Index) :
    (enterExterior S G).comp (returnToSection S G) = exteriorSection S G := by
  ext1 x
  rfl

private theorem alternatingPower_apply {X Y : Type*} [AddCommMonoid X] [Module ℂ X] [TopologicalSpace X]
    [AddCommMonoid Y] [Module ℂ Y] [TopologicalSpace Y] [ContinuousAdd X] [ContinuousAdd Y]
    (U : Y →L[ℂ] X) (V : X →L[ℂ] Y) (R : X →L[ℂ] X) (v : Y) (n : ℕ) :
    (((U.comp V).comp R)^n) (U v) = U ((((V.comp R).comp U)^n) v) := by
  induction n with
  | zero => simp only [pow_zero,one_apply_eq_self]
  | succ n ih => simp only [pow_succ',mul_apply_eq_comp,comp_apply,ih]

/-- The retained block of an operator for the prescribed low modes. -/
def retainedBlock (S : Finset Index) (T : PolynomialGraphEnd) : lowGraph 0 S →L[ℂ] lowGraph 0 S :=
  (lowGraph 0 S).orthogonalProjectionOnto.comp (T.comp (lowGraph 0 S).subtypeL)

/-- The entering interface after restriction to the finite exterior section. -/
def finiteEnteringBlock (S G : Finset Index) (T : PolynomialGraphEnd) : lowGraph 0 S →L[ℂ] lowGraph 0 G :=
  ((returnToSection S G).comp (exteriorGraph 0 S).orthogonalProjectionOnto).comp
    (T.comp (lowGraph 0 S).subtypeL)

/-- The outgoing interface composed with extension from the finite section. -/
def finiteLeavingBlock (S G : Finset Index) (T : PolynomialGraphEnd) : lowGraph 0 G →L[ℂ] lowGraph 0 S :=
  (lowGraph 0 S).orthogonalProjectionOnto.comp
    (T.comp ((exteriorGraph 0 S).subtypeL.comp (enterExterior S G)))

/-- The affine finite-section step of the exterior relaxation. -/
def finiteRelaxationBlock (S G : Finset Index) (T : PolynomialGraphEnd) (η : ℂ) :
    lowGraph 0 G →L[ℂ] lowGraph 0 G :=
  (returnToSection S G).comp (enterExterior S G) - η •
    (((returnToSection S G).comp (exteriorGraph 0 S).orthogonalProjectionOnto).comp
      (T.comp ((exteriorGraph 0 S).subtypeL.comp (enterExterior S G))))

/-- An operator with only finite-dimensional intermediate spaces. -/
def finiteNeumannEffective (S G : Finset Index) (T : PolynomialGraphEnd) (η : ℂ) (m : ℕ) :
    lowGraph 0 S →L[ℂ] lowGraph 0 S :=
  retainedBlock S T - η • ((finiteLeavingBlock S G T).comp
    ((∑ j ∈ Finset.range (m+1), (finiteRelaxationBlock S G T η)^j).comp (finiteEnteringBlock S G T)))

/-- The exact Fourier path result evaluated as finite-dimensional operator
products. The auxiliary section may contain retained labels as well. -/
theorem neumannSchurApply_eq_finiteNeumannEffective (A : TrigTensor) (E : ℝ) (z : Fin 3 → ℂ)
    (S G : Finset Index) (η : ℂ) (m : ℕ) (v : lowGraph 0 S) (hG : pathLabels A S (m+1) ⊆ G) :
    neumannSchurApply A E z S η m v =
      finiteNeumannEffective S G (complexFormPencil A.field A.boundedField E z) η m v := by
  let T := complexFormPencil A.field A.boundedField E z
  let U := enterExterior S G
  let V := returnToSection S G
  let R := exteriorRelaxation A E z S η
  let w := ComplexResidual.lowerBlock A.field A.boundedField E z S v
  have hw : ExteriorFourierSupported (S.biUnion A.outgoing) w :=
    exteriorProjection_fourierSupported S _ _ (A.complexFormPencil_fourierSupported E z S v.1
      ((fourierGraphSupported_iff_mem_lowGraph S v.1).mpr v.2))
  have hG₀ : S.biUnion A.outgoing ⊆ G := by
    have h := (pathLabels_mono A S (show 1 ≤ m+1 by omega)).trans hG
    exact h
  have hwfix : U (V w) = w := by
    change ((enterExterior S G).comp (returnToSection S G)) w = w
    rw [enterExterior_returnToSection]
    exact exteriorSection_eq_self_of_supported S G w (fun n hn => hw n (fun hm => hn (hG₀ hm)))
  have hR : (V.comp R).comp U = finiteRelaxationBlock S G T η := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [V,U,R,T,finiteRelaxationBlock,exteriorRelaxation,complexExteriorCompression,comp_apply,
      sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul]
  have hpow (j : ℕ) : (((exteriorSection S G).comp R)^j) w =
      U (((finiteRelaxationBlock S G T η)^j) (V w)) := by
    rw [← hR,← enterExterior_returnToSection]
    change (((U.comp V).comp R)^j) w = _
    rw [← alternatingPower_apply U V R,hwfix]
  rw [neumannSchurApply_eq_section A E z S G η m v hG]
  change _ - ComplexResidual.upperBlock A.field A.boundedField E z S
    (η • ∑ j ∈ Finset.range (m+1), (((exteriorSection S G).comp R)^j) w) = _
  simp only [hpow,← map_sum]
  simp only [map_smul]
  simp only [finiteNeumannEffective,sub_apply,smul_apply,comp_apply,sum_apply]
  rfl

/-- Material coordinates and the physical energy are the polynomial
variables. The energy is the `none` coordinate. -/
def materialEnergyPoint {ι : Type*} (v : ι → ℝ) (E : ℝ) : Option ι → ℂ :=
  fun j => j.elim (E : ℂ) (fun i => (v i : ℂ))

private def energyTerm : PolynomialGraphEnd := -((formGraphValue 0).adjoint.comp (formGraphValue 0))

/-- The graph pencil changes affinely with every material coordinate and
with the energy. -/
theorem formPencil_coefficientField_affine {ι : Type*} [Fintype ι] (C : Field) (B : ι → Field)
    (hC : BoundedField C) (hB : ∀ i, BoundedField (B i)) (k : Phase) (v : ι → ℝ) (E : ℝ) :
    formPencil (coefficientField C B v) (coefficientField_bounded C B hC hB v) E k =
      formPencil C hC 0 k + ∑ i, (materialEnergyPoint v E i) •
        (i.elim energyTerm (fun l => formPencil (B l) (hB l) 0 k)) := by
  let atom (l : ι) (i j : Fin 3) : PolynomialGraphEnd :=
    (shiftedFormGrad k i).adjoint.comp ((fieldEntryCLM (B l) (hB l) i j).comp (shiftedFormGrad k j))
  have he : (∑ i, ∑ j, ∑ l, (v l : ℂ) • atom l i j) = ∑ l, (v l : ℂ) • (∑ i, ∑ j, atom l i j) := by
    simp only [Finset.smul_sum]
    calc
      _ = ∑ i, ∑ l, ∑ j, (v l : ℂ) • atom l i j := by
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  let base : PolynomialGraphEnd := ∑ i, ∑ j, (shiftedFormGrad k i).adjoint.comp
    ((fieldEntryCLM C hC i j).comp (shiftedFormGrad k j))
  let mass : PolynomialGraphEnd := (formGraphValue 0).adjoint.comp (formGraphValue 0)
  have hc (i j : Fin 3) := fieldEntryCLM_coefficientField C B hC hB v i j
  calc
    _ = base+(∑ i, ∑ j, ∑ l, (v l : ℂ) • atom l i j)-(E : ℂ) • mass := by
      simp only [formPencil,base,mass,atom,hc,add_comp,comp_add,finsetSum_comp,comp_finsetSum,
        smul_comp,comp_smul,Finset.sum_add_distrib]
    _ = _ := by
      rw [he]
      simp only [Fintype.sum_option,materialEnergyPoint,Option.elim_none,Option.elim_some,energyTerm,formPencil,
        Complex.ofReal_zero,zero_smul,sub_zero,smul_neg,base,mass,atom]
      abel

abbrev SectionLabel (S : Finset Index) := {n : Index // n ∈ S}

private def sectionBasis (S : Finset Index) : Module.Basis (SectionLabel S) ℂ (lowGraph 0 S) :=
  (Pi.basisFun ℂ (SectionLabel S)).map (lowGraphCoordinateEquiv 0 S).symm.toLinearEquiv

private def sectionMatrix (S G : Finset Index) (L : lowGraph 0 S →L[ℂ] lowGraph 0 G) :
    Matrix (SectionLabel G) (SectionLabel S) ℂ :=
  LinearMap.toMatrix (sectionBasis S) (sectionBasis G) L.toLinearMap

private theorem sectionMatrix_comp (S F G : Finset Index) (L : lowGraph 0 F →L[ℂ] lowGraph 0 G)
    (R : lowGraph 0 S →L[ℂ] lowGraph 0 F) :
    sectionMatrix S G (L.comp R) = sectionMatrix F G L * sectionMatrix S F R :=
  LinearMap.toMatrix_comp (sectionBasis S) (sectionBasis F) (sectionBasis G) L.toLinearMap R.toLinearMap

private theorem sectionMatrix_pow (S : Finset Index) (L : lowGraph 0 S →L[ℂ] lowGraph 0 S) (n : ℕ) :
    sectionMatrix S S (L^n) = (sectionMatrix S S L)^n := by
  induction n with
  | zero => simp [sectionMatrix]
  | succ n ih => rw [pow_succ,pow_succ,show L^n * L = (L^n).comp L from rfl,sectionMatrix_comp,ih]

private theorem sectionMatrix_sub (S G : Finset Index) (L M : lowGraph 0 S →L[ℂ] lowGraph 0 G) :
    sectionMatrix S G (L-M) = sectionMatrix S G L - sectionMatrix S G M :=
  map_sub (LinearMap.toMatrix (sectionBasis S) (sectionBasis G)) L.toLinearMap M.toLinearMap

private theorem sectionMatrix_smul (S G : Finset Index) (η : ℂ) (L : lowGraph 0 S →L[ℂ] lowGraph 0 G) :
    sectionMatrix S G (η • L) = η • sectionMatrix S G L :=
  map_smul (LinearMap.toMatrix (sectionBasis S) (sectionBasis G)) η L.toLinearMap

private theorem sectionMatrix_sum {I : Type*} (S G : Finset Index) (X : Finset I)
    (L : I → lowGraph 0 S →L[ℂ] lowGraph 0 G) :
    sectionMatrix S G (∑ i ∈ X, L i) = ∑ i ∈ X, sectionMatrix S G (L i) := by
  classical
  induction X using Finset.induction_on with
  | empty => simp [sectionMatrix]
  | insert i X hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
    exact map_add (LinearMap.toMatrix (sectionBasis S) (sectionBasis G)) (L i).toLinearMap _

private def compressedMatrixLinear (S G : Finset Index)
    (L : formGraph 0 →L[ℂ] lowGraph 0 G) (R : lowGraph 0 S →L[ℂ] formGraph 0) :
    PolynomialGraphEnd →ₗ[ℂ] Matrix (SectionLabel G) (SectionLabel S) ℂ where
  toFun T := sectionMatrix S G (L.comp (T.comp R))
  map_add' T U := by
    change sectionMatrix S G (L.comp ((T+U).comp R)) = _
    rw [add_comp,comp_add]
    exact map_add (LinearMap.toMatrix (sectionBasis S) (sectionBasis G)) _ _
  map_smul' c T := by
    change sectionMatrix S G (L.comp ((c • T).comp R)) = _
    rw [smul_comp,comp_smul]
    exact sectionMatrix_smul S G c _

private abbrev retainMat (S : Finset Index) :=
  compressedMatrixLinear S S (lowGraph 0 S).orthogonalProjectionOnto (lowGraph 0 S).subtypeL

private abbrev leaveMat (S G : Finset Index) :=
  compressedMatrixLinear G S (lowGraph 0 S).orthogonalProjectionOnto
    ((exteriorGraph 0 S).subtypeL.comp (enterExterior S G))

private abbrev enterMat (S G : Finset Index) :=
  compressedMatrixLinear S G ((returnToSection S G).comp (exteriorGraph 0 S).orthogonalProjectionOnto)
    (lowGraph 0 S).subtypeL

private abbrev compressMat (S G : Finset Index) :=
  compressedMatrixLinear G G ((returnToSection S G).comp (exteriorGraph 0 S).orthogonalProjectionOnto)
    ((exteriorGraph 0 S).subtypeL.comp (enterExterior S G))

private def stepBase (S G : Finset Index) : Matrix (SectionLabel G) (SectionLabel G) ℂ :=
  sectionMatrix G G ((returnToSection S G).comp (enterExterior S G))

private theorem finiteNeumannEffective_det_eq (S G : Finset Index) (T : PolynomialGraphEnd) (η : ℂ) (m : ℕ) :
    (finiteNeumannEffective S G T η m).det =
      (finiteNeumannSchur (retainMat S T) (leaveMat S G T) (enterMat S G T)
        (stepBase S G-η • compressMat S G T) η m).det := by
  rw [show (finiteNeumannEffective S G T η m).det = (sectionMatrix S S (finiteNeumannEffective S G T η m)).det
    from LinearMap.det_toMatrix (sectionBasis S) _ |>.symm]
  congr 1
  unfold finiteNeumannEffective finiteNeumannSchur
  rw [sectionMatrix_sub,sectionMatrix_smul,sectionMatrix_comp,sectionMatrix_comp,sectionMatrix_sum]
  simp_rw [sectionMatrix_pow,finiteRelaxationBlock,sectionMatrix_sub,sectionMatrix_smul]
  rw [Matrix.mul_assoc]
  rfl

private def blockPolynomial {ι I J : Type*} [Fintype ι] (base : Matrix I J ℂ)
    (L : PolynomialGraphEnd →ₗ[ℂ] Matrix I J ℂ) (T₀ : PolynomialGraphEnd) (T : ι → PolynomialGraphEnd) :
    Matrix I J (MvPolynomial ι ℂ) := affineMatrixPolynomial (base+L T₀) (fun x => L (T x))

private theorem blockPolynomial_eval {ι I J : Type*} [Fintype ι] (v : ι → ℂ) (base : Matrix I J ℂ)
    (L : PolynomialGraphEnd →ₗ[ℂ] Matrix I J ℂ) (T₀ : PolynomialGraphEnd) (T : ι → PolynomialGraphEnd) :
    (blockPolynomial base L T₀ T).map (MvPolynomial.eval v) = base+L (T₀+∑ x, v x • T x) := by
  rw [blockPolynomial,affineMatrixPolynomial_eval,map_add,map_sum]
  simp only [map_smul,add_assoc]

/-- A single multivariate polynomial computes the finite Schur determinant
of an affine graph pencil. All coefficients of the scalar polynomial
depend only on the fixed sections, phase, and relaxation parameters. -/
def neumannDetPolynomial {ι : Type*} [Fintype ι] (S G : Finset Index)
    (T₀ : PolynomialGraphEnd) (T : ι → PolynomialGraphEnd) (η : ℂ) (m : ℕ) : MvPolynomial ι ℂ :=
  (finiteNeumannSchur (blockPolynomial 0 (retainMat S) T₀ T)
    (blockPolynomial 0 (leaveMat S G) T₀ T) (blockPolynomial 0 (enterMat S G) T₀ T)
    (blockPolynomial (stepBase S G) ((-η) • compressMat S G) T₀ T) (MvPolynomial.C η) m).det

/-- Substitution into the polynomial agrees exactly with the determinant
of the sectioned, degree-`m` operator. -/
theorem neumannDetPolynomial_eval {ι : Type*} [Fintype ι] (S G : Finset Index)
    (T₀ : PolynomialGraphEnd) (T : ι → PolynomialGraphEnd) (η : ℂ) (m : ℕ) (v : ι → ℂ) :
    MvPolynomial.eval v (neumannDetPolynomial S G T₀ T η m) =
      (finiteNeumannEffective S G (T₀+∑ x, v x • T x) η m).det := by
  rw [neumannDetPolynomial,finiteNeumannSchur_eval,finiteNeumannEffective_det_eq]
  simp only [blockPolynomial_eval,zero_add,LinearMap.smul_apply,neg_smul,sub_eq_add_neg]

private theorem pathLabels_eq_of_frequencies_eq {A B : TrigTensor} (h : A.frequencies = B.frequencies)
    (S : Finset Index) (m : ℕ) : pathLabels A S m = pathLabels B S m := by
  have hout : A.outgoing = B.outgoing := by
    funext n
    unfold TrigTensor.outgoing
    rw [h]
  induction m with
  | zero => rfl
  | succ m ih =>
    change (pathLabels A S m).biUnion A.outgoing = (pathLabels B S m).biUnion B.outgoing
    rw [ih,hout]

private theorem formPencil_eq_of_field_eq {A B : Field} (h : A = B)
    (hA : BoundedField A) (hB : BoundedField B) (E : ℝ) (k : Phase) :
    formPencil A hA E k = formPencil B hB E k := by
  subst B
  rfl

/-- Exact finite-dimensional operator for the affine real pencil at the
specified physical phase. The common section depends on the support and
the Neumann degree, while the operator depends on the tensor and energy. -/
def affineTensorNeumannEffective {ι : Type*} (A : (ι → ℝ) → TrigTensor) (k : Phase)
    (S : Finset Index) (η : ℂ) (m : ℕ) (v : ι → ℝ) (E : ℝ) : lowGraph 0 S →L[ℂ] lowGraph 0 S :=
  finiteNeumannEffective S (pathLabels (A 0) S (m+1)) (formPencil (A v).field (A v).boundedField E k) η m

/-- For any fixed phase, an affine finite-support family has a single
polynomial in its real material coordinates and real energy whose value
is the determinant of the actual finite-order Schur approximation.
The affine directions may vary the mean matrix. -/
theorem affineTensor_exists_neumannDetPolynomial {ι : Type*} [Fintype ι]
    (A : (ι → ℝ) → TrigTensor) (C : TrigTensor) (B : ι → TrigTensor)
    (hA : ∀ v, (A v).field = coefficientField C.field (fun l => (B l).field) v)
    (hF : ∀ v, (A v).frequencies = (A 0).frequencies) (k : Phase) (S : Finset Index) (η : ℂ) (m : ℕ) :
    ∃ p : MvPolynomial (Option ι) ℂ, ∀ (v : ι → ℝ) (E : ℝ),
      MvPolynomial.eval (materialEnergyPoint v E) p = (affineTensorNeumannEffective A k S η m v E).det ∧
      ∀ u : lowGraph 0 S,
        affineTensorNeumannEffective A k S η m v E u =
          neumannSchurApply (A v) E (fun i => (k i : ℂ)) S η m u := by
  let G := pathLabels (A 0) S (m+1)
  let T₀ := formPencil C.field C.boundedField 0 k
  let T (j : Option ι) : PolynomialGraphEnd :=
    j.elim energyTerm (fun l => formPencil (B l).field (B l).boundedField 0 k)
  refine ⟨neumannDetPolynomial S G T₀ T η m,?_⟩
  intro v E
  have hPencil := formPencil_coefficientField_affine C.field (fun l => (B l).field) C.boundedField
    (fun l => (B l).boundedField) k v E
  have hT : formPencil (A v).field (A v).boundedField E k = T₀+∑ x, materialEnergyPoint v E x • T x :=
    (formPencil_eq_of_field_eq (hA v) (A v).boundedField _ E k).trans hPencil
  refine ⟨?_,?_⟩
  · rw [neumannDetPolynomial_eval,← hT]
    rfl
  · intro u
    have h := neumannSchurApply_eq_finiteNeumannEffective (A v) E (fun i => (k i : ℂ)) S G η m u
      (by rw [pathLabels_eq_of_frequencies_eq (hF v)])
    rw [← formPencil_eq_complexFormPencil (A v).field (A v).boundedField E k] at h
    exact h.symm

/-- The literal finite Fourier arrays admit the same polynomial, with a
single finite section across every material and energy value. -/
theorem _root_.PeriodicAcoustic.FourierArrayFamily.exists_neumannDetPolynomial {ι : Type*} [Fintype ι]
    (F : FourierArrayFamily ι) (k : Phase) (S : Finset Index) (η : ℂ) (m : ℕ) :
    ∃ p : MvPolynomial (Option ι) ℂ, ∀ (v : ι → ℝ) (E : ℝ),
      MvPolynomial.eval (materialEnergyPoint v E) p = (affineTensorNeumannEffective F.tensor k S η m v E).det ∧
      ∀ u : lowGraph 0 S,
        affineTensorNeumannEffective F.tensor k S η m v E u =
          neumannSchurApply (F.tensor v) E (fun i => (k i : ℂ)) S η m u := by
  let C := constantTensor F.background F.backgroundSymmetric
  apply affineTensor_exists_neumannDetPolynomial F.tensor C F.basisTensor _ (fun _ => rfl)
  intro v
  rw [F.tensor_field]
  have hC : C.field = fun _ => F.background := by
    funext x i j
    exact constantTensor_field _ _ _ _ _
  rw [hC]

end PeriodicAcoustic.Class43
