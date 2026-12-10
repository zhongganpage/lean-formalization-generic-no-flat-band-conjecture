import PeriodicAcoustic.FormHilbert
import PeriodicAcoustic.FieldMultiplier
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Analytic.Constructions

/-! The weak Bloch pencil on one fixed Hilbert space. Expansion of the two
shifted gradients gives an operator-valued polynomial of degree at most two.
The same polynomial extends the real-phase pencil to complex phases. -/

noncomputable section

open scoped BigOperators InnerProduct InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Physical shifted gradient on the fixed periodic form domain. -/
def shiftedFormGrad (k : Phase) (j : Fin 3) : formGraph 0 →L[ℂ] CellL2 :=
  formGraphGrad 0 j + (k j : ℂ) • formGraphValue 0

/-- Real-phase Riesz representative of the shifted weak form minus E times the mass form. -/
def formPencil (A : Field) (hA : BoundedField A) (E : ℝ) (k : Phase) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  (∑ i, ∑ j, (shiftedFormGrad k i)†.comp
    ((fieldEntryCLM A hA i j).comp (shiftedFormGrad k j))) -
    (E : ℂ) • (formGraphValue 0)†.comp (formGraphValue 0)

theorem inner_formPencil (A : Field) (hA : BoundedField A) (E : ℝ) (k : Phase)
    (v u : formGraph 0) :
    inner ℂ v (formPencil A hA E k u) =
      (∑ i, ∑ j, inner ℂ (shiftedFormGrad k i v) (fieldEntryCLM A hA i j (shiftedFormGrad k j u))) -
        (E : ℂ) * inner ℂ (formGraphValue 0 v) (formGraphValue 0 u) := by
  simp only [formPencil, sub_apply, sum_apply, ContinuousLinearMap.comp_apply, smul_apply,
    inner_sub_right, inner_sum, ContinuousLinearMap.adjoint_inner_right]
  rw [inner_smul_right v _ (E : ℂ), ContinuousLinearMap.adjoint_inner_right]

private def coefficientOperator (P Q : formGraph 0 →L[ℂ] CellL2) (M : CellL2 →L[ℂ] CellL2) :
    formGraph 0 →L[ℂ] formGraph 0 := P†.comp (M.comp Q)

/-- The holomorphic phase extension, expressed using its constant coefficient
operators. Complex phases enter both gradient factors without conjugation. -/
def complexFormPencil (A : Field) (hA : BoundedField A) (E : ℝ) (z : Fin 3 → ℂ) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  (∑ i, ∑ j, (coefficientOperator (formGraphGrad 0 i) (formGraphGrad 0 j) (fieldEntryCLM A hA i j) +
    z j • coefficientOperator (formGraphGrad 0 i) (formGraphValue 0) (fieldEntryCLM A hA i j) +
    z i • coefficientOperator (formGraphValue 0) (formGraphGrad 0 j) (fieldEntryCLM A hA i j) +
    (z i * z j) • coefficientOperator (formGraphValue 0) (formGraphValue 0) (fieldEntryCLM A hA i j))) -
    (E : ℂ) • (formGraphValue 0)†.comp (formGraphValue 0)

theorem formPencil_eq_complexFormPencil (A : Field) (hA : BoundedField A) (E : ℝ) (k : Phase) :
    formPencil A hA E k = complexFormPencil A hA E (fun i => (k i : ℂ)) := by
  unfold formPencil complexFormPencil
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [shiftedFormGrad, coefficientOperator, map_add, map_smulₛₗ, Complex.conj_ofReal,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, smul_add, smul_smul, mul_comm (k j : ℂ) (k i : ℂ)]
  abel

private theorem analytic_smul_fixed {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f : D → ℂ} {x : D} (hf : AnalyticAt ℂ f x)
    (v : V) : AnalyticAt ℂ (fun t => f t • v) x :=
  hf.fun_smul analyticAt_const

/-- The complex extension is analytic in the norm of bounded operators. -/
theorem analyticAt_complexFormPencil (A : Field) (hA : BoundedField A) (E : ℝ) (z : Fin 3 → ℂ) :
    AnalyticAt ℂ (complexFormPencil A hA E) z := by
  have hcoord (j : Fin 3) : AnalyticAt ℂ (fun w : Fin 3 → ℂ => w j) z :=
    (ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z
  unfold complexFormPencil
  apply AnalyticAt.fun_sub _ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (((analyticAt_const.fun_add (analytic_smul_fixed (hcoord j) _)).fun_add
    (analytic_smul_fixed (hcoord i) _)).fun_add (analytic_smul_fixed ((hcoord i).fun_mul (hcoord j)) _))

theorem analyticAt_formPencil (A : Field) (hA : BoundedField A) (E : ℝ) (k : Phase) :
    AnalyticAt ℝ (formPencil A hA E) k := by
  have hp : formPencil A hA E = fun t => complexFormPencil A hA E (fun i => (t i : ℂ)) :=
    funext (formPencil_eq_complexFormPencil A hA E)
  let inc : Phase →L[ℝ] (Fin 3 → ℂ) :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : Phase →L[ℝ] ℝ)
  rw [hp]
  change AnalyticAt ℝ (complexFormPencil A hA E ∘ inc) k
  exact ((analyticAt_complexFormPencil A hA E (inc k)).restrictScalars (𝕜 := ℝ)).comp
    (inc.analyticAt k)

end PeriodicAcoustic
