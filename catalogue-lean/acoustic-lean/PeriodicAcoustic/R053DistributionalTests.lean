import PeriodicAcoustic.R053DistributionalRegularization

/-! Character tests for the weak directional equation and coefficient derivative. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Remark053

attribute [local instance] circleHaarMeasureSpace

variable {d : Type*} [Fintype d]

theorem multiplierTest_integrable (B : BoundedTorusMultiplier d) (u : TorusL2 d)
    (n : d → ℤ) :
    Integrable (fun x => mFourier (-n) x * (B.value x*u x)) (torusMeasure d) := by
  have h := L2.integrable_inner (𝕜 := ℂ) (mFourierLp 2 n) (B.prodL2 u)
  refine h.congr ?_
  filter_upwards [B.prodL2_ae u,coeFn_mFourierLp 2 n] with x hB hn
  simp only [RCLike.inner_apply',hB,hn,mFourier_neg]

theorem multiplierTest_integral (B : BoundedTorusMultiplier d) (u : TorusL2 d)
    (n : d → ℤ) :
    (∫ x, mFourier (-n) x * (B.value x*u x) ∂torusMeasure d) =
      mFourierCoeff (B.prodL2 u) n := by
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [B.prodL2_ae u] with x hx
  rw [hx,smul_eq_mul]

/-- The coefficient equation is exactly the distributional test obtained
by pairing the expanded pencil against an arbitrary Fourier character. -/
theorem distributionalDirectionalEquation_iff_character_tests (ω : d → ℝ) (p τ : ℝ)
    (B DB V : BoundedTorusMultiplier d) (u : TorusL2 d) :
    DistributionalDirectionalEquation ω p τ B DB V u ↔
      ∀ n : d → ℤ,
        let z := covariantDirectionSymbol ω p τ n
        (∫ x, mFourier (-n) x *
          ((z*z*B.value x-z*DB.value x-V.value x)*u x) ∂torusMeasure d) = 0 := by
  have htest (n : d → ℤ) :
      let z := covariantDirectionSymbol ω p τ n
      (∫ x, mFourier (-n) x *
        ((z*z*B.value x-z*DB.value x-V.value x)*u x) ∂torusMeasure d) =
        z * (z * mFourierCoeff (B.prodL2 u) n - mFourierCoeff (DB.prodL2 u) n) -
          mFourierCoeff (V.prodL2 u) n := by
    let z := covariantDirectionSymbol ω p τ n
    change (∫ x, mFourier (-n) x *
      ((z*z*B.value x-z*DB.value x-V.value x)*u x) ∂torusMeasure d) = _
    simp_rw [show ∀ x, mFourier (-n) x *
      ((z*z*B.value x-z*DB.value x-V.value x)*u x) =
        z*z*(mFourier (-n) x*(B.value x*u x)) -
          z*(mFourier (-n) x*(DB.value x*u x)) -
          mFourier (-n) x*(V.value x*u x) by intro; ring]
    have hB := (multiplierTest_integrable B u n).const_mul (z*z)
    have hDB := (multiplierTest_integrable DB u n).const_mul z
    have hV := multiplierTest_integrable V u n
    have hOuter := integral_sub (hB.sub hDB) hV
    simp only [Pi.sub_apply] at hOuter
    rw [hOuter,integral_sub hB hDB,
      integral_const_mul,integral_const_mul,multiplierTest_integral,
      multiplierTest_integral,multiplierTest_integral]
    ring
  constructor
  · intro h n
    dsimp only
    rw [htest n,h n,sub_self]
  · intro h n
    exact sub_eq_zero.mp ((htest n).symm.trans (h n))


end PeriodicAcoustic.Remark053
