import PeriodicAcoustic.Class227EndpointWindow
import PeriodicAcoustic.Class52FiniteMatrix

/-! The literal Class 227 box and shifted normalized finite comparison. -/

noncomputable section

open UnitAddTorus Matrix Set
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace

namespace PeriodicAcoustic.Inertia.R159

open Class49 Class52
attribute [local instance] circleHaarMeasureSpace

def class227IndexEquiv : ℤ × ℤ × ℤ ≃ Index where
  toFun v := ![v.1,v.2.1,v.2.2]
  invFun r := (r 0,r 1,r 2)
  left_inv _ := rfl
  right_inv r := by ext j; fin_cases j <;> rfl

private instance (r : Index) : Decidable (Class227PlaneLabel r) := by
  unfold Class227PlaneLabel
  infer_instance

def class227Core : Finset Index :=
  (((Finset.Icc (-7 : ℤ) 7).product
    ((Finset.Icc (-5 : ℤ) 4).product (Finset.Icc (-5 : ℤ) 4))).map
      class227IndexEquiv.toEmbedding).filter fun r => ¬ Class227PlaneLabel r

theorem mem_class227Core (r : Index) :
    r ∈ class227Core ↔
      (-7 ≤ r 0 ∧ r 0 ≤ 7) ∧ (-5 ≤ r 1 ∧ r 1 ≤ 4) ∧ (-5 ≤ r 2 ∧ r 2 ≤ 4) ∧
        ¬ Class227PlaneLabel r := by
  simp [class227Core, class227IndexEquiv, and_assoc]
  rfl

theorem card_class227Core : class227Core.card = 1496 := by decide +kernel

def class227AngularOutputs : Finset Index :=
  class227Core.filter fun r => r-angularAxialStep ∈ class227Core

def class227OuterAngular : Set Index :=
  {r | (r 1 < -5 ∨ 4 < r 1) ∨ (r 2 < -5 ∨ 4 < r 2)}

theorem class227AngularOutputs_disjoint_outer :
    Disjoint (↑class227AngularOutputs : Set Index) class227OuterAngular := by
  apply Set.disjoint_left.mpr
  intro r hr hout
  have hi := (mem_class227Core r).mp (Finset.mem_filter.mp hr).1
  rcases hi with ⟨_,hx,hz,_⟩
  change (r 1 < -5 ∨ 4 < r 1) ∨ (r 2 < -5 ∨ 4 < r 2) at hout
  omega

def class227AxialOutputBox : Finset Index :=
  ((Finset.Icc (-7 : ℤ) 9).product
    ((Finset.Icc (-5 : ℤ) 6).product (Finset.Icc (-5 : ℤ) 5))).map
      class227IndexEquiv.toEmbedding

private def axialStencilOffsets : Fin 5 → List Index :=
  ![[0,g 2 0 1],[0,g 0 1 0],[0,g 0 1 1],[0,g 0 1 0,g 1 1 0,g 1 2 0],
    [0,g 0 1 0,g 1 1 1,g 1 2 1]]

private theorem axialStencilOffsets_eq (j : Fin 5) :
    axialStencilOffsets j = (squareStencil j).map Prod.fst := by fin_cases j <;> rfl

def class227AxialOutputs (j : Fin 5) : Finset Index :=
  class227AxialOutputBox.filter fun r =>
    (axialStencilOffsets j).all fun g => decide ((r-g) 0 = 0 ∨ r-g ∈ class227Core)

theorem class227AxialOutputs_retained (j : Fin 5) (r : Index) (hr : r ∈ class227AxialOutputs j) :
    retainStencilOutput (squareStencil j) class227Core r := by
  unfold class227AxialOutputs at hr
  have hb := (Finset.mem_filter.mp hr).2
  rw [List.all_eq_true] at hb
  intro p hp hn
  have hg : p.1 ∈ axialStencilOffsets j := by
    rw [axialStencilOffsets_eq]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  exact (of_decide_eq_true (hb _ hg)).resolve_left hn

def class227AngularRow (ε : ℝ) (r : Index) (v : class227Core → ℂ) : ℂ :=
  extendCoefficients class227Core v r +
    ((ε * angularSign r : ℝ) : ℂ) * extendCoefficients class227Core v (r-angularAxialStep)

theorem class227AngularRow_eq (ε : ℝ) (r : Index) (hr : r ∈ class227AngularOutputs) (f : CellL2) :
    class227AngularRow ε r (fun q => mFourierCoeff f q) = angularPair ε f r := by
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hr
  simp [class227AngularRow, angularPair, extendCoefficients, h1, h2]

def class227CoreDiagonal (r : Index) : ℝ :=
  (2/25)*(r 0 : ℝ)^2 + 2*angularCornerMin r

def class227CoreForm (ε e : ℝ) (v : class227Core → ℂ) : ℝ :=
  (∑ r : class227Core, (class227CoreDiagonal r-e)*‖v r‖^2) +
  (∑ r ∈ class227AngularOutputs,
    (|angularCornerDifference r|/2)*‖class227AngularRow ε r v‖^2) +
  (∑ j : Fin 5, ∑ r ∈ class227AxialOutputs j,
    ((squareWeightNumerator j : ℝ)/50)*‖finiteStencilRow (squareStencil j) class227Core r v‖^2)

private def coreEntryEval (r : Index) : (class227Core → ℂ) →ₗ[ℂ] ℂ :=
  if h : r ∈ class227Core then LinearMap.proj ⟨r,h⟩ else 0

private theorem coreEntryEval_apply (r : Index) (v : class227Core → ℂ) :
    coreEntryEval r v = extendCoefficients class227Core v r := by
  by_cases h : r ∈ class227Core <;> simp [h, coreEntryEval, extendCoefficients]

private def coreAngularLinear (ε : ℝ) (r : Index) : (class227Core → ℂ) →ₗ[ℂ] ℂ :=
  coreEntryEval r + ((ε * angularSign r : ℝ) : ℂ) • coreEntryEval (r-angularAxialStep)

def class227AngularEntry (ε : ℝ) (r : Index) (i : class227Core) : ℂ :=
  coreAngularLinear ε r (Pi.single i 1)

theorem sum_mul_class227AngularEntry (ε : ℝ) (r : Index) (v : class227Core → ℂ) :
    (∑ j : class227Core, v j * class227AngularEntry ε r j) = class227AngularRow ε r v := by
  have he : coreAngularLinear ε r v = class227AngularRow ε r v := by
    simp only [coreAngularLinear, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      coreEntryEval_apply, class227AngularRow]
  rw [← he]
  simp only [class227AngularEntry, ← smul_eq_mul (v _) ((_ : ℂ)), ← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Pi.single_apply]

def class227CoreMatrix (ε e : ℝ) : Matrix class227Core class227Core ℂ :=
  Matrix.diagonal (fun r : class227Core => ((class227CoreDiagonal r-e : ℝ) : ℂ)) +
  (∑ r ∈ class227AngularOutputs, ((|angularCornerDifference r|/2 : ℝ) : ℂ) •
    Matrix.gram ℂ (class227AngularEntry ε r)) +
  (∑ j : Fin 5, ∑ r ∈ class227AxialOutputs j, (((squareWeightNumerator j : ℝ)/50 : ℝ) : ℂ) •
    Matrix.gram ℂ (finiteStencilEntry (squareStencil j) class227Core r))

theorem class227CoreMatrix_isHermitian (ε e : ℝ) : (class227CoreMatrix ε e).IsHermitian := by
  unfold class227CoreMatrix
  let A (r : Index) : Matrix class227Core class227Core ℂ :=
    ((|angularCornerDifference r|/2 : ℝ) : ℂ) • Matrix.gram ℂ (class227AngularEntry ε r)
  let B (j : Fin 5) (r : Index) : Matrix class227Core class227Core ℂ :=
    (((squareWeightNumerator j : ℝ)/50 : ℝ) : ℂ) •
      Matrix.gram ℂ (finiteStencilEntry (squareStencil j) class227Core r)
  change (Matrix.diagonal _ + (∑ r ∈ class227AngularOutputs, A r) +
    (∑ j : Fin 5, ∑ r ∈ class227AxialOutputs j, B j r)).IsHermitian
  apply IsHermitian.add
  · apply IsHermitian.add
    · apply isHermitian_diagonal_iff.mpr
      intro i
      exact Complex.conj_ofReal _
    · exact isSelfAdjoint_sum class227AngularOutputs (x := A) fun r _ =>
        (Matrix.isHermitian_gram ℂ (class227AngularEntry ε r)).smul
          (Complex.conj_ofReal (|angularCornerDifference r|/2))
  · exact isSelfAdjoint_sum Finset.univ (x := fun j => ∑ r ∈ class227AxialOutputs j, B j r) fun j _ =>
      isSelfAdjoint_sum (class227AxialOutputs j) (x := B j) fun r _ =>
        (Matrix.isHermitian_gram ℂ (finiteStencilEntry (squareStencil j) class227Core r)).smul
          (Complex.conj_ofReal ((squareWeightNumerator j : ℝ)/50))

theorem class227CoreMatrix_quadratic (ε e : ℝ) (v : class227Core → ℂ) :
    (star v ⬝ᵥ class227CoreMatrix ε e *ᵥ v).re = class227CoreForm ε e v := by
  have hD :
      (star v ⬝ᵥ Matrix.diagonal (fun r : class227Core =>
        ((class227CoreDiagonal r-e : ℝ) : ℂ)) *ᵥ v).re =
        ∑ r : class227Core, (class227CoreDiagonal r-e)*‖v r‖^2 := by
    simp only [dotProduct,Complex.re_sum,Pi.star_apply,Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_left_comm]
    change (((class227CoreDiagonal r-e : ℝ) : ℂ) * (conj (v r)*v r)).re = _
    rw [mul_comm (conj (v r)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hG (a : ℝ) (g : class227Core → ℂ) :
      (star v ⬝ᵥ ((a : ℂ) • Matrix.gram ℂ g) *ᵥ v).re =
        a*‖∑ i : class227Core, v i * g i‖^2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.star_dotProduct_gram_mulVec]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner]
  unfold class227CoreMatrix class227CoreForm
  simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.sum_mulVec,
    dotProduct_sum, Complex.re_sum]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) hD ?_) ?_
  · exact Finset.sum_congr rfl fun r _ => by rw [hG,sum_mul_class227AngularEntry]
  · exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun r _ => by rw [hG,sum_mul_finiteStencilEntry]

end PeriodicAcoustic.Inertia.R159
