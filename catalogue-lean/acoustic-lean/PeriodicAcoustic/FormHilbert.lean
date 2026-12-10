import PeriodicAcoustic.FourierDomain
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The weak form domain as a closed Hilbert subspace of the product of its
value and its three shifted derivatives. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

abbrev FormAmbient := PiLp 2 (fun _ : Option (Fin 3) => CellL2)

/-- The n-th Fourier coefficient as a continuous functional on physical L². -/
def coefficientCLM (n : Index) : CellL2 →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : Index => ℂ) 2 n).comp
    mFourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem coefficientCLM_apply (n : Index) (u : CellL2) :
    coefficientCLM n u = mFourierCoeff u n := by
  rw [← mFourierBasis_repr]
  rfl

private def derivativeConstraint (k : Phase) (j : Fin 3) (n : Index) :
    FormAmbient →L[ℂ] ℂ :=
  (coefficientCLM n).comp (PiLp.proj 2 _ (some j)) -
    (momentum k n j : ℂ) • (coefficientCLM n).comp (PiLp.proj 2 _ none)

/-- The graph of the shifted gradient is a closed linear subspace. -/
def formGraph (k : Phase) : Submodule ℂ FormAmbient :=
  ⨅ j, ⨅ n, (derivativeConstraint k j n).ker

theorem mem_formGraph (k : Phase) (u : FormAmbient) :
    u ∈ formGraph k ↔ ∀ j n, mFourierCoeff (u (some j)) n =
      (momentum k n j : ℂ) * mFourierCoeff (u none) n := by
  simp [formGraph, derivativeConstraint, LinearMap.mem_ker, sub_eq_zero]

theorem isClosed_formGraph (k : Phase) : IsClosed (formGraph k : Set FormAmbient) := by
  simp only [formGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun j => isClosed_iInter fun n => (derivativeConstraint k j n).isClosed_ker

instance (k : Phase) : CompleteSpace (formGraph k) :=
  (isClosed_formGraph k).completeSpace_coe

/-- The graph representation stores exactly the original value and derivatives. -/
def formGraphEquiv (k : Phase) : formGraph k ≃ FormVector k where
  toFun u := ⟨u.1 none, fun j => u.1 (some j), (mem_formGraph k u.1).mp u.2⟩
  invFun u := ⟨WithLp.toLp 2 (fun i : Option (Fin 3) => i.elim u.val u.grad),
    (mem_formGraph k _).mpr u.grad_coeff⟩
  left_inv u := by
    apply Subtype.ext
    ext j
    cases j <;> rfl
  right_inv u := rfl

theorem formGraph_norm_sq (k : Phase) (u : formGraph k) :
    ‖u‖ ^ 2 = ‖(formGraphEquiv k u).val‖ ^ 2 +
      ∑ j, ‖(formGraphEquiv k u).grad j‖ ^ 2 := by
  change ‖u.1‖ ^ 2 = ‖u.1 none‖ ^ 2 + ∑ j : Fin 3, ‖u.1 (some j)‖ ^ 2
  rw [PiLp.norm_eq_sum (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.rpow_two, Fintype.sum_option]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The physical value is a continuous coordinate projection on the graph. -/
def formGraphValue (k : Phase) : formGraph k →L[ℂ] CellL2 :=
  (PiLp.proj 2 _ none).comp (formGraph k).subtypeL

/-- The shifted derivatives are continuous coordinate projections. -/
def formGraphGrad (k : Phase) (j : Fin 3) : formGraph k →L[ℂ] CellL2 :=
  (PiLp.proj 2 _ (some j)).comp (formGraph k).subtypeL

/-- The exterior subspace imposes a zero value coefficient on the observed
finite set. Each constraint is continuous for the graph norm. -/
def exteriorGraph (k : Phase) (S : Finset Index) : Submodule ℂ (formGraph k) :=
  ⨅ n ∈ S, ((coefficientCLM n).comp (formGraphValue k)).ker

theorem mem_exteriorGraph (k : Phase) (S : Finset Index) (u : formGraph k) :
    u ∈ exteriorGraph k S ↔ ∀ n ∈ S, mFourierCoeff (formGraphEquiv k u).val n = 0 := by
  simp only [exteriorGraph, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, coefficientCLM_apply]
  rfl

theorem isClosed_exteriorGraph (k : Phase) (S : Finset Index) :
    IsClosed (exteriorGraph k S : Set (formGraph k)) := by
  simp only [exteriorGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    ((coefficientCLM n).comp (formGraphValue k)).isClosed_ker

instance (k : Phase) (S : Finset Index) : CompleteSpace (exteriorGraph k S) :=
  (isClosed_exteriorGraph k S).completeSpace_coe

end PeriodicAcoustic
