import PeriodicAcoustic.Class59TransverseRows
import PeriodicAcoustic.Class59RetainedFourierOperator

/-! The finite-band block multiplier in Fourier variables is exactly
physical multiplication by its transverse matrix symbol. -/

noncomputable section

open Matrix MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class59

open Class35

attribute [local instance] circleHaarMeasureSpace

abbrev RetainedMatrix := Matrix RetainedRow RetainedRow ℂ

abbrev blockCLM := Matrix.toEuclideanCLM (n := RetainedRow) (𝕜 := ℂ)

def transverseMaterialSymbol (D : RetainedMatrix) (A : Fin 5 → RetainedMatrix)
    (y : Class43.TransverseCell) : RetainedMatrix :=
  D + ∑ k, (mFourier (resonantShift k) y • A k +
    mFourier (-resonantShift k) y • (A k)ᴴ)

private def physicalBlockTerm (A : RetainedMatrix) (q : TransverseMode)
    (u : ReflectedBlocks (Fin 4)) (i : RetainedRow) : TransverseL2 :=
  ∑ j, A i j • transverseCharacterProduct q (transversePhysicalRow j u)

private def physicalBlockSum (D : RetainedMatrix) (A : Fin 5 → RetainedMatrix)
    (u : ReflectedBlocks (Fin 4)) (i : RetainedRow) : TransverseL2 :=
  (∑ j, D i j • transversePhysicalRow j u) +
    ∑ k, (physicalBlockTerm (A k) (resonantShift k) u i +
      physicalBlockTerm (A k)ᴴ (-resonantShift k) u i)

private theorem blockCLM_adjoint (A : RetainedMatrix) :
    (blockCLM A).adjoint = blockCLM Aᴴ := by
  change star (blockCLM A) = _
  rw [← map_star]
  rfl

private theorem physicalBlockTerm_coeff (A : RetainedMatrix) (q m : TransverseMode)
    (u : ReflectedBlocks (Fin 4)) (i : RetainedRow) :
    mFourierCoeff (physicalBlockTerm A q u i) m = ∑ j, A i j*u (m-q) j := by
  unfold physicalBlockTerm
  rw [← mFourierBasis_repr]
  simp only [map_sum,map_smul,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,mFourierBasis_repr,
    smul_eq_mul,transverseCharacterProduct_coeff,transversePhysicalRow_coeff]

private theorem transversePhysicalRow_operator (D : RetainedMatrix) (A : Fin 5 → RetainedMatrix)
    (u : ReflectedBlocks (Fin 4)) (i : RetainedRow) :
    transversePhysicalRow i (transverseMaterialOperator (blockCLM D) (fun k => blockCLM (A k)) u) =
      physicalBlockSum D A u i := by
  apply (mFourierBasis (d := Fin 2)).repr.injective
  apply lp.ext
  funext m
  simp only [mFourierBasis_repr,transversePhysicalRow_coeff,transverseMaterialOperator_apply,
    PiLp.add_apply,WithLp.ofLp_sum,Finset.sum_apply,physicalBlockSum]
  simp only [blockCLM_adjoint,euclideanBlock_apply]
  rw [← mFourierBasis_repr]
  simp only [map_add,map_sum,map_smul,lp.coeFn_add,Pi.add_apply,lp.coeFn_sum,Finset.sum_apply,
    lp.coeFn_smul,Pi.smul_apply,mFourierBasis_repr,
    physicalBlockTerm_coeff,transversePhysicalRow_coeff,smul_eq_mul,sub_neg_eq_add]

private theorem coeFn_sum_ae {ι : Type*} (s : Finset ι) (f : ι → TransverseL2) :
    ∀ᵐ y ∂(volume : Measure Class43.TransverseCell), (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero (μ := (volume : Measure Class43.TransverseCell)) (E := ℂ) (p := 2)] with y hy
    simpa only [Finset.sum_empty,Pi.zero_apply] using hy
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j),ih] with y hy hs
    rw [hy,Pi.add_apply,hs]

private theorem physicalBlockTerm_ae (A : RetainedMatrix) (q : TransverseMode)
    (u : ReflectedBlocks (Fin 4)) (i : RetainedRow) :
    ∀ᵐ y ∂(volume : Measure Class43.TransverseCell),
      physicalBlockTerm A q u i y = ∑ j, A i j*mFourier q y*transversePhysicalRow j u y := by
  have hs (j : RetainedRow) :
      ∀ᵐ y ∂(volume : Measure Class43.TransverseCell),
        (A i j • transverseCharacterProduct q (transversePhysicalRow j u)) y =
          A i j*mFourier q y*transversePhysicalRow j u y := by
    filter_upwards [Lp.coeFn_smul (A i j) (transverseCharacterProduct q (transversePhysicalRow j u)),
      transverseCharacterProduct_ae q (transversePhysicalRow j u)] with y h₁ h₂
    rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,mul_assoc]
  unfold physicalBlockTerm
  filter_upwards [coeFn_sum_ae Finset.univ
    (fun j => A i j • transverseCharacterProduct q (transversePhysicalRow j u)),ae_all_iff.mpr hs] with y hy hz
  rw [hy]
  exact Finset.sum_congr rfl (fun j _ => hz j)

theorem transversePhysicalRow_operator_ae (D : RetainedMatrix) (A : Fin 5 → RetainedMatrix)
    (u : ReflectedBlocks (Fin 4)) (i : RetainedRow) :
    ∀ᵐ y ∂(volume : Measure Class43.TransverseCell),
      transversePhysicalRow i (transverseMaterialOperator (blockCLM D) (fun k => blockCLM (A k)) u) y =
        (transverseMaterialSymbol D A y *ᵥ (fun j => transversePhysicalRow j u y)) i := by
  classical
  rw [transversePhysicalRow_operator]
  let d (j : RetainedRow) := D i j • transversePhysicalRow j u
  let B (k : Fin 5) := physicalBlockTerm (A k) (resonantShift k) u i
  let C (k : Fin 5) := physicalBlockTerm (A k)ᴴ (-resonantShift k) u i
  have hd (j : RetainedRow) := Lp.coeFn_smul (D i j) (transversePhysicalRow j u)
  have hb (k : Fin 5) := physicalBlockTerm_ae (A k) (resonantShift k) u i
  have hc (k : Fin 5) := physicalBlockTerm_ae (A k)ᴴ (-resonantShift k) u i
  have hAdd (k : Fin 5) := Lp.coeFn_add (B k) (C k)
  change ∀ᵐ y, ((∑ j, d j) + ∑ k, (B k+C k)) y = _
  filter_upwards [Lp.coeFn_add (∑ j, d j) (∑ k, (B k+C k)),coeFn_sum_ae Finset.univ d,
    coeFn_sum_ae Finset.univ (fun k => B k+C k),ae_all_iff.mpr hd,ae_all_iff.mpr hb,
    ae_all_iff.mpr hc,ae_all_iff.mpr hAdd] with y h₀ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₀,Pi.add_apply,h₁,h₂]
  have hd' (j : RetainedRow) : d j y = D i j*transversePhysicalRow j u y := by
    simpa only [Pi.smul_apply,smul_eq_mul] using h₃ j
  change ∀ k, B k y = _ at h₄
  change ∀ k, C k y = _ at h₅
  simp only [h₆,Pi.add_apply,h₄,h₅,hd']
  simp only [transverseMaterialSymbol,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mulVec,dotProduct,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem transverseMaterialSymbol_pairing_integrable (D : RetainedMatrix) (A : Fin 5 → RetainedMatrix)
    (u v : ReflectedBlocks (Fin 4)) :
    Integrable (fun y : Class43.TransverseCell =>
      star (fun i => transversePhysicalRow i u y) ⬝ᵥ
        (transverseMaterialSymbol D A y *ᵥ (fun j => transversePhysicalRow j v y))) volume := by
  let T := transverseMaterialOperator (blockCLM D) (fun k => blockCLM (A k))
  have hInt : Integrable (fun y : Class43.TransverseCell =>
      ∑ i : RetainedRow, inner ℂ (transversePhysicalRow i u y) (transversePhysicalRow i (T v) y)) volume :=
    integrable_finsetSum _ (fun i _ => L2.integrable_inner _ _)
  refine hInt.congr ?_
  filter_upwards [ae_all_iff.mpr (fun i => transversePhysicalRow_operator_ae D A v i)] with y hy
  simp only [dotProduct,Pi.star_apply,Complex.star_def,RCLike.inner_apply',T,hy]

theorem transverseMaterialOperator_pairing_eq_integral (D : RetainedMatrix) (A : Fin 5 → RetainedMatrix)
    (u v : ReflectedBlocks (Fin 4)) :
    inner ℂ u (transverseMaterialOperator (blockCLM D) (fun k => blockCLM (A k)) v) =
      ∫ y : Class43.TransverseCell, star (fun i => transversePhysicalRow i u y) ⬝ᵥ
        (transverseMaterialSymbol D A y *ᵥ (fun j => transversePhysicalRow j v y)) := by
  rw [transverseBlock_inner_eq_physicalRows]
  simp only [L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ => L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => transversePhysicalRow_operator_ae D A v i)] with y hy
  simp only [dotProduct,Pi.star_apply,Complex.star_def,RCLike.inner_apply',hy]

theorem retainedMaterialSymbol_eq (y : Class43.TransverseCell) :
    transverseMaterialSymbol (retainedComplexCoefficient 0)
      (fun k => retainedComplexCoefficient (resonantShift k)) y = retainedSignedMatrix y := by
  ext i j
  rw [retainedSignedMatrix_eq_directional y i j]
  simp only [transverseMaterialSymbol,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,← retainedComplexCoefficient_neg]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by rw [mul_comm (mFourier _ y),mul_comm (mFourier _ y)])

/-- The literal retained operator pairs as multiplication by the literal
eight-row physical matrix. -/
theorem retainedFourierOperator_pairing_eq_integral (u v : ReflectedBlocks (Fin 4)) :
    inner ℂ u (retainedFourierOperator v) =
      ∫ y : Class43.TransverseCell, star (fun i => transversePhysicalRow i u y) ⬝ᵥ
        (retainedSignedMatrix y *ᵥ (fun j => transversePhysicalRow j v y)) := by
  unfold retainedFourierOperator retainedConstantBlock retainedDirectionalBlock
  rw [transverseMaterialOperator_pairing_eq_integral]
  simp only [retainedMaterialSymbol_eq]

end PeriodicAcoustic.Class59
