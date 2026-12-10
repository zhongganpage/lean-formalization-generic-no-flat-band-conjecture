import PeriodicAcoustic.RationalComplexFourier
import PeriodicAcoustic.WeightedTestedRows

/-! Dimensionless Gaussian-rational matrices for a finite pair of Schur
trials, together with the exact finite Gram checks used on their norms. -/

noncomputable section

open MeasureTheory UnitAddTorus Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- A finite sum of physical graph modes has exactly the prescribed
finite coefficient vector. -/
def finiteGraphSynthesis (F : Finset Index) (v : F → ℂ) : formGraph 0 :=
  ∑ m : F, v m • fourierGraphMode m.1

theorem finiteGraphSynthesis_coeff (F : Finset Index) (v : F → ℂ) (n : Index) :
    mFourierCoeff (formGraphValue 0 (finiteGraphSynthesis F v)) n = if hn : n ∈ F then v ⟨n,hn⟩ else 0 := by
  classical
  let C := (coefficientCLM n).comp (formGraphValue 0)
  have hc (u : formGraph 0) : C u = mFourierCoeff (formGraphValue 0 u) n := coefficientCLM_apply _ _
  rw [← hc (finiteGraphSynthesis F v),finiteGraphSynthesis,map_sum]
  have ht (m : F) : C (v m • fourierGraphMode m.1) = if n = m.1 then v m else 0 := by
    rw [map_smul,hc,fourierGraphMode_coeff,smul_eq_mul]
    by_cases hm : n = m.1 <;> simp [hm]
  simp only [ht]
  by_cases hn : n ∈ F
  · have e (m : F) : (if n = m.1 then v m else 0) = if (⟨n,hn⟩ : F) = m then v m else 0 := by
      simp [Subtype.ext_iff]
    simp only [e,Finset.sum_ite_eq,Finset.mem_univ,ite_true,dite_eq_left hn]
  · have hne (m : F) : n ≠ m.1 := fun h => hn (h.symm ▸ m.property)
    simp [hne,hn]

theorem finiteGraphSynthesis_supported (F : Finset Index) (v : F → ℂ) :
    FourierGraphSupported F (finiteGraphSynthesis F v) := by
  intro n hn
  rw [finiteGraphSynthesis_coeff,dite_eq_right hn]

theorem finiteGraphSynthesis_coefficients (F : Finset Index) {u : formGraph 0}
    (hu : FourierGraphSupported F u) : finiteGraphSynthesis F (finiteFourierCoefficients F u) = u := by
  apply formGraph_eq_of_fourierCoefficients
  intro n
  rw [finiteGraphSynthesis_coeff]
  by_cases hn : n ∈ F
  · simp [hn,finiteFourierCoefficients]
  · simp [hn,hu n hn]

private theorem RationalTrigTensor.inner_complexFormPencil_single (A : RationalTrigTensor)
    (q : Fin 3 → GaussianRat) (e : ℚ) (n m : Index) :
    inner ℂ (fourierGraphMode n)
      (complexFormPencil A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit*(e : ℝ))
        (rationalPhysicalComplexPhase q) (fourierGraphMode m)) =
    (fourierEnergyUnit : ℂ)*GaussianRat.toComplex (A.pencilEntry q e n m) := by
  have hm : FourierGraphSupported {m} (fourierGraphMode m) := by
    intro i hi
    rw [fourierGraphMode_coeff,ite_eq_right (mt Finset.mem_singleton.mpr hi)]
  rw [A.inner_complexFormPencil_rational_matrix q e {m} _ hm]
  simp only [Finset.sum_singleton,fourierGraphMode_coeff,ite_true,mul_one]

private theorem tested_smul_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : H) (r : ℂ) : inner ℂ a (r • b) = r*inner ℂ a b := inner_smul_right _ _ _

/-- Tested rows of the adjoint on a finite physical input are given by
the conjugate transpose of the rational pencil matrix. -/
theorem RationalTrigTensor.inner_complexFormPencil_adjoint_mulVec (A : RationalTrigTensor)
    (q : Fin 3 → GaussianRat) (e : ℚ) (S F : Finset Index) (u : formGraph 0)
    (hu : FourierGraphSupported F u) (n : S) :
    inner ℂ (fourierGraphMode n.1)
      ((complexFormPencil A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit*(e : ℝ))
        (rationalPhysicalComplexPhase q)).adjoint u) =
    (fourierEnergyUnit : ℂ) * ((GaussianRat.complexMatrix (A.pencilMatrix q e F S)ᴴ) *ᵥ
      finiteFourierCoefficients F u) n := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  conv_lhs => rw [← finiteGraphSynthesis_coefficients F hu,finiteGraphSynthesis,inner_sum]
  rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [@tested_smul_right (formGraph 0) _ (Submodule.innerProductSpace (formGraph 0)),
    ← inner_conj_symm, A.inner_complexFormPencil_single q e m.1 n.1]
  simp only [map_mul,Complex.conj_ofReal,GaussianRat.complexMatrix,
    Matrix.map_apply,Matrix.conjTranspose_apply,RationalTrigTensor.pencilMatrix,
    GaussianRat.toComplex_star,finiteFourierCoefficients]
  ring

namespace RationalTrigTensor

/-- The trial columns in the physical Fourier coefficients on the finite
exterior support. The left trial acts on the tested weak rows. -/
structure SchurTrial (S F : Finset Index) where
  right : Matrix F S GaussianRat
  left : Matrix S F GaussianRat

variable (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ) {S F : Finset Index}

/-- Finite right residual on the prescribed exterior output rows. -/
def rightSchurResidual (X : SchurTrial S F) (G : Finset Index) : Matrix G S GaussianRat :=
  A.pencilMatrix q e G S - A.pencilMatrix q e G F * X.right

/-- Finite left residual on the prescribed exterior input rows. -/
def leftSchurResidual (X : SchurTrial S F) (G : Finset Index) : Matrix S G GaussianRat :=
  A.pencilMatrix q e S G - X.left * A.pencilMatrix q e F G

/-- The finite two-sided trial Schur matrix. -/
def trialSchurMatrix (X : SchurTrial S F) : Matrix S S GaussianRat :=
  A.pencilMatrix q e S S - A.pencilMatrix q e S F * X.right - X.left * A.rightSchurResidual q e X F

/-- The right residual acts on a finite coefficient vector by the two
corresponding pencil blocks. -/
theorem rightSchurResidual_mulVec (X : SchurTrial S F) (G : Finset Index) (v : S → ℂ) :
    GaussianRat.complexMatrix (A.rightSchurResidual q e X G) *ᵥ v =
      GaussianRat.complexMatrix (A.pencilMatrix q e G S) *ᵥ v -
        GaussianRat.complexMatrix (A.pencilMatrix q e G F) *ᵥ (GaussianRat.complexMatrix X.right *ᵥ v) := by
  simp [rightSchurResidual,GaussianRat.complexMatrix,sub_mulVec,mulVec_mulVec,Matrix.map_sub]

/-- The adjoint left residual is written using the adjoint pencil blocks. -/
theorem leftSchurResidual_adjoint_mulVec (X : SchurTrial S F) (G : Finset Index) (v : S → ℂ) :
    GaussianRat.complexMatrix (A.leftSchurResidual q e X G)ᴴ *ᵥ v =
      GaussianRat.complexMatrix (A.pencilMatrix q e S G)ᴴ *ᵥ v -
        GaussianRat.complexMatrix (A.pencilMatrix q e F G)ᴴ *ᵥ (GaussianRat.complexMatrix X.leftᴴ *ᵥ v) := by
  simp [leftSchurResidual,GaussianRat.complexMatrix,sub_mulVec,mulVec_mulVec,Matrix.map_sub]

/-- The trial Schur matrix subtracts the low rows of the right trial and
the left action on the exterior right residual. -/
theorem trialSchurMatrix_mulVec (X : SchurTrial S F) (v : S → ℂ) :
    GaussianRat.complexMatrix (A.trialSchurMatrix q e X) *ᵥ v =
      GaussianRat.complexMatrix (A.pencilMatrix q e S S) *ᵥ v -
        GaussianRat.complexMatrix (A.pencilMatrix q e S F) *ᵥ (GaussianRat.complexMatrix X.right *ᵥ v) -
      GaussianRat.complexMatrix X.left *ᵥ (GaussianRat.complexMatrix (A.rightSchurResidual q e X F) *ᵥ v) := by
  simp [trialSchurMatrix,GaussianRat.complexMatrix,sub_mulVec,mulVec_mulVec,Matrix.map_sub]

end RationalTrigTensor

end PeriodicAcoustic
