import PeriodicAcoustic.EtaBalancedRayModes
import PeriodicAcoustic.FourierChartPullback
import PeriodicAcoustic.Class43CrossingRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The plane state and a one-dimensional mean-zero resonance give the full crossing basis. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace Matrix

namespace PeriodicAcoustic.Remark149

open Class43 Inertia.R159

abbrev etaBalancedKernel (η b : ℝ) (negative : Bool) :=
  (formPencil (etaField η) (etaField_bounded η) (etaBalancedEnergy b 0)
    (etaBalancedPhase negative b)).ker

/-- The coefficient of the constant Fourier character on the crossing. -/
def etaBalancedMean (η b : ℝ) (negative : Bool) :
    etaBalancedKernel η b negative →ₗ[ℂ] ℂ :=
  (innerSL ℂ (mFourierBasis (d := Fin 3) (0 : Index))).toLinearMap.comp
    ((formGraphValue 0).toLinearMap.comp (etaBalancedKernel η b negative).subtype)

private theorem etaBalancedConstant_chart (k : Phase) :
    fibreChart k (phaseGraphMode 0 (0 : Index)) = modeVector k 0 := by
  apply FormVector.val_injective k
  rw [chart_value, phaseGraphMode_value]
  rfl

def etaBalancedConstant (η b : ℝ) (negative : Bool) : etaBalancedKernel η b negative :=
  ⟨phaseGraphMode 0 (0 : Index), by
    let k := etaBalancedPhase negative b
    let E := etaBalancedEnergy b 0
    change formPencil (etaField η) (etaField_bounded η) E k (phaseGraphMode 0 (0 : Index)) = 0
    apply ext_inner_left ℂ
    intro v
    have hmode : etaBalancedMode negative 0 = (0 : Index) := by
      cases negative <;> simp [etaBalancedMode, Class49.g]
    have hx := etaBalanced_weakEquation η b negative 0 (fibreChart k v)
    rw [hmode, chart_value] at hx
    rw [inner_formPencil_physical, ← chart_apply, ← chart_apply,
      etaBalancedConstant_chart, hx, phaseGraphMode_value, inner_zero_right]
    exact sub_self _⟩

theorem etaBalancedMean_constant (η b : ℝ) (negative : Bool) :
    etaBalancedMean η b negative (etaBalancedConstant η b negative) = 1 := by
  change inner ℂ (mFourierBasis (0 : Index)) (formGraphValue 0 (phaseGraphMode 0 (0 : Index))) = 1
  rw [phaseGraphMode_value]
  exact (orthonormal_iff_ite.mp (mFourierBasis (d := Fin 3)).orthonormal) 0 0

/-- A nonzero mean-zero eigenvector spans the mean-zero subspace when its
dimension is one. Together with the plane state it spans the entire kernel. -/
theorem etaBalanced_basis_of_meanZero_finrank_one (η b : ℝ) (hη : |η| < 1)
    (negative : Bool)
    (hDim : Module.finrank ℂ (etaBalancedMean η b negative).ker = 1)
    (φ : (etaBalancedMean η b negative).ker) (hφ : φ ≠ 0) :
    ∃ B : Module.Basis (Fin 2) ℂ (etaBalancedKernel η b negative),
      ((B 0 : etaBalancedKernel η b negative) : formGraph 0) = phaseGraphMode 0 (0 : Index) ∧
      B 1 = (φ : etaBalancedKernel η b negative) := by
  let K := etaBalancedKernel η b negative
  let M := etaBalancedMean η b negative
  let e := etaBalancedConstant η b negative
  have he : M e = 1 := etaBalancedMean_constant η b negative
  have hRange : M.range = ⊤ := LinearMap.range_eq_top.mpr fun c =>
    ⟨c • e, by rw [map_smul, he, smul_eq_mul, mul_one]⟩
  have ha : 0 < min (1/50 : ℝ) (1-|η|) := lt_min (by norm_num) (sub_pos.mpr hη)
  let hFinite : FiniteDimensional ℂ K := (formPencil_finite_ker_closed_range (etaField η)
    (etaField_bounded η) _ ha (etaField_elliptic η) (etaBalancedEnergy b 0)
      (etaBalancedPhase negative b)).1
  have hK := M.finrank_range_add_finrank_ker
  rw [hRange, finrank_top, Module.finrank_self, hDim] at hK
  let f : Fin 2 → K := ![e,(φ : K)]
  have hf : LinearIndependent ℂ f := by
    apply linearIndependent_fin2.mpr
    refine ⟨fun hz => hφ (Subtype.ext hz), ?_⟩
    intro c hc
    have hmean := congrArg M hc
    change M (c • (φ : K)) = M e at hmean
    have hzero : M φ = 0 := φ.property
    simp [hzero, he] at hmean
  let B := basisOfLinearIndependentOfCardEqFinrank hf (by simpa using hK)
  have hApply : ⇑B = f := coe_basisOfLinearIndependentOfCardEqFinrank hf _
  refine ⟨B, ?_, ?_⟩
  · rw [show B 0 = f 0 from congrFun hApply 0]
    rfl
  · rw [show B 1 = f 1 from congrFun hApply 1]
    rfl

end PeriodicAcoustic.Remark149
