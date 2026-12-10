import PeriodicAcoustic.Class18FrozenFundamentalBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact variation of constants for each frozen scalar flux channel. -/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix

namespace PeriodicAcoustic.Class18

open Class69

def frozenFluxAdjugate (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (u p : ℝ → ℂ) (t : ℝ) (i : Fin 2) : ℂ :=
  if i = 0 then (F t 1 1 : ℂ)*u t-(F t 0 1 : ℂ)*p t
  else (F t 0 0 : ℂ)*p t-(F t 1 0 : ℂ)*u t

theorem frozenFluxAdjugate_hasDerivAt
    (a W : ℝ → ℝ) (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hValue : ∀ t j, HasDerivAt (fun s => F s 0 j) (a t*F t 1 j) t)
    (hFlux : ∀ t j, HasDerivAt (fun s => F s 1 j) (W t*F t 0 j) t)
    (u p r s : ℝ → ℂ)
    (hu : ∀ t, HasDerivAt u ((a t:ℂ)*p t+r t) t)
    (hp : ∀ t, HasDerivAt p ((W t:ℂ)*u t+s t) t)
    (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun t => frozenFluxAdjugate F u p t i) (frozenFluxAdjugate F r s t i) t := by
  fin_cases i
  · change HasDerivAt (fun t => frozenFluxAdjugate F u p t 0) (frozenFluxAdjugate F r s t 0) t
    have h₁ := ((hFlux t 1).ofReal_comp).mul (hu t)
    have h₂ := ((hValue t 1).ofReal_comp).mul (hp t)
    have h := h₁.sub h₂
    have hEq : ((↑(W t*F t 0 1):ℂ)*u t+(F t 1 1:ℂ)*((a t:ℂ)*p t+r t)) -
        ((↑(a t*F t 1 1):ℂ)*p t+(F t 0 1:ℂ)*((W t:ℂ)*u t+s t)) =
        (F t 1 1:ℂ)*r t-(F t 0 1:ℂ)*s t := by push_cast; ring
    rw [hEq] at h
    convert h using 1 <;> rfl
  · change HasDerivAt (fun t => frozenFluxAdjugate F u p t 1) (frozenFluxAdjugate F r s t 1) t
    have h₁ := ((hValue t 0).ofReal_comp).mul (hp t)
    have h₂ := ((hFlux t 0).ofReal_comp).mul (hu t)
    have h := h₁.sub h₂
    have hEq : ((↑(a t*F t 1 0):ℂ)*p t+(F t 0 0:ℂ)*((W t:ℂ)*u t+s t)) -
        ((↑(W t*F t 0 0):ℂ)*u t+(F t 1 0:ℂ)*((a t:ℂ)*p t+r t)) =
        (F t 0 0:ℂ)*s t-(F t 1 0:ℂ)*r t := by push_cast; ring
    rw [hEq] at h
    convert h using 1 <;> rfl

theorem frozenFluxAdjugate_continuous
    (a W : ℝ → ℝ) (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hValue : ∀ t j, HasDerivAt (fun s => F s 0 j) (a t*F t 1 j) t)
    (hFlux : ∀ t j, HasDerivAt (fun s => F s 1 j) (W t*F t 0 j) t)
    (r s : ℝ → ℂ) (hr : Continuous r) (hs : Continuous s) (i : Fin 2) :
    Continuous (fun t => frozenFluxAdjugate F r s t i) := by
  have hF (j k : Fin 2) : Continuous (fun t => (F t j k:ℂ)) := by
    apply Complex.continuous_ofReal.comp
    apply continuous_iff_continuousAt.mpr
    intro t
    fin_cases j
    · exact (hValue t k).continuousAt
    · exact (hFlux t k).continuousAt
  unfold frozenFluxAdjugate
  by_cases h : i=0
  · simp only [h,ite_true]
    exact ((hF 1 1).mul hr).sub ((hF 0 1).mul hs)
  · simp only [h,ite_false]
    exact ((hF 0 0).mul hs).sub ((hF 1 0).mul hr)

theorem frozenFluxAdjugate_integral_eq_sub
    (a W : ℝ → ℝ) (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hValue : ∀ t j, HasDerivAt (fun s => F s 0 j) (a t*F t 1 j) t)
    (hFlux : ∀ t j, HasDerivAt (fun s => F s 1 j) (W t*F t 0 j) t)
    (u p r s : ℝ → ℂ) (hr : Continuous r) (hs : Continuous s)
    (hu : ∀ t, HasDerivAt u ((a t:ℂ)*p t+r t) t)
    (hp : ∀ t, HasDerivAt p ((W t:ℂ)*u t+s t) t)
    (t : ℝ) (i : Fin 2) :
    (∫ v in (0:ℝ)..t, frozenFluxAdjugate F r s v i) =
      frozenFluxAdjugate F u p t i-frozenFluxAdjugate F u p 0 i :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => frozenFluxAdjugate_hasDerivAt a W F hValue hFlux u p r s hu hp v i)
    ((frozenFluxAdjugate_continuous a W F hValue hFlux r s hr hs i).intervalIntegrable _ _)

theorem frozenFluxAdjugate_reconstruct
    (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (hDet : (F t).det = 1)
    (u p : ℝ → ℂ) :
    (F t).map Complex.ofReal *ᵥ (fun i => frozenFluxAdjugate F u p t i) =
      ![u t,p t] := by
  have hd : (F t 0 0:ℂ)*(F t 1 1:ℂ)-(F t 0 1:ℂ)*(F t 1 0:ℂ) = 1 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,← Matrix.det_fin_two,hDet,
      Complex.ofReal_one]
  funext i
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  fin_cases i
  · change (F t 0 0:ℂ)*frozenFluxAdjugate F u p t 0+(F t 0 1:ℂ)*frozenFluxAdjugate F u p t 1 = u t
    simp only [frozenFluxAdjugate,ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false]
    linear_combination u t*hd
  · change (F t 1 0:ℂ)*frozenFluxAdjugate F u p t 0+(F t 1 1:ℂ)*frozenFluxAdjugate F u p t 1 = p t
    simp only [frozenFluxAdjugate,ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false]
    linear_combination p t*hd

end PeriodicAcoustic.Class18
