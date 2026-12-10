import PeriodicAcoustic.R053DistributionalRegularization

/-! Weak testing of the directional pencil on its full second-order test domain. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Remark053

attribute [local instance] circleHaarMeasureSpace

variable {d : Type*} [Fintype d]

/-- The adjoint first directional factor on test values. -/
def adjointDirection (q : ℂ) (φ dφ : TorusL2 d) : TorusL2 d :=
  conj q • φ - dφ

/-- The adjoint squared directional factor on second-order test values. -/
def adjointDirectionSquared (q : ℂ) (φ dφ ddφ : TorusL2 d) : TorusL2 d :=
  ddφ - (2*conj q) • dφ + (conj q)^2 • φ

/-- The distribution pairing, anti-linear in the test function. The
three terms are the expanded equation Q²(Bu) − Q(DB·u) − Vu, Q=iP. -/
def directionalDistributionPairing (p τ : ℝ) (B DB V : BoundedTorusMultiplier d)
    (u φ dφ ddφ : TorusL2 d) : ℂ :=
  let q := shiftConstant p τ
  inner ℂ (adjointDirectionSquared q φ dφ ddφ) (B.prodL2 u) -
    inner ℂ (adjointDirection q φ dφ) (DB.prodL2 u) -
    inner ℂ φ (V.prodL2 u)

private theorem adjointDirection_coeff (ω : d → ℝ) (p τ : ℝ)
    {φ dφ : TorusL2 d} (h : InDirectionalGraph ω φ dφ) (n : d → ℤ) :
    conj (mFourierCoeff (adjointDirection (shiftConstant p τ) φ dφ) n) =
      covariantDirectionSymbol ω p τ n * conj (mFourierCoeff φ n) := by
  rw [adjointDirection,torusFourier_sub,torusFourier_smul,h n]
  simp only [map_sub,map_mul,Complex.conj_conj,Complex.conj_ofReal,Complex.conj_I,
    covariantDirectionSymbol]
  ring

private theorem adjointDirectionSquared_coeff (ω : d → ℝ) (p τ : ℝ)
    {φ dφ ddφ : TorusL2 d} (h : InDirectionalGraph ω φ dφ)
    (h' : InDirectionalGraph ω dφ ddφ) (n : d → ℤ) :
    conj (mFourierCoeff (adjointDirectionSquared (shiftConstant p τ) φ dφ ddφ) n) =
      (covariantDirectionSymbol ω p τ n)^2 * conj (mFourierCoeff φ n) := by
  rw [adjointDirectionSquared,torusFourier_add,torusFourier_sub,torusFourier_smul,
    torusFourier_smul,h' n,h n]
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,Complex.conj_conj,
    Complex.conj_ofReal,Complex.conj_I,covariantDirectionSymbol]
  ring

theorem directionalDistributionPairing_eq_tsum (ω : d → ℝ) (p τ : ℝ)
    (B DB V : BoundedTorusMultiplier d) (u φ dφ ddφ : TorusL2 d)
    (h : InDirectionalGraph ω φ dφ) (h' : InDirectionalGraph ω dφ ddφ) :
    directionalDistributionPairing p τ B DB V u φ dφ ddφ =
      ∑' n : d → ℤ, conj (mFourierCoeff φ n) *
        (covariantDirectionSymbol ω p τ n *
          (covariantDirectionSymbol ω p τ n * mFourierCoeff (B.prodL2 u) n -
            mFourierCoeff (DB.prodL2 u) n) - mFourierCoeff (V.prodL2 u) n) := by
  let q := shiftConstant p τ
  have hp (x y : TorusL2 d) :
      HasSum (fun n : d → ℤ => conj (mFourierCoeff x n) * mFourierCoeff y n) (inner ℂ x y) := by
    simpa only [L2.inner_def,RCLike.inner_apply'] using hasSum_prod_mFourierCoeff x y
  let h₁ := hp (adjointDirectionSquared q φ dφ ddφ) (B.prodL2 u)
  let h₂ := hp (adjointDirection q φ dφ) (DB.prodL2 u)
  let h₃ := hp φ (V.prodL2 u)
  symm
  apply HasSum.tsum_eq
  apply HasSum.congr_fun ((h₁.sub h₂).sub h₃)
  intro n
  change _ =
    conj (mFourierCoeff (adjointDirectionSquared (shiftConstant p τ) φ dφ ddφ) n) *
      mFourierCoeff (B.prodL2 u) n -
    conj (mFourierCoeff (adjointDirection (shiftConstant p τ) φ dφ) n) *
      mFourierCoeff (DB.prodL2 u) n -
    conj (mFourierCoeff φ n) * mFourierCoeff (V.prodL2 u) n
  rw [adjointDirectionSquared_coeff ω p τ h h',adjointDirection_coeff ω p τ h]
  ring

private theorem mode_coefficient [DecidableEq (d → ℤ)] (j n : d → ℤ) :
    mFourierCoeff (mFourierLp 2 j) n = if n = j then 1 else 0 := by
  rw [← mFourierBasis_repr,HilbertBasis.repr_apply_apply,coe_mFourierBasis]
  exact (orthonormal_iff_ite.mp (orthonormal_mFourier (d := d))) n j

/-- Character tests and arbitrary tests with two L² directional derivatives
are interchangeable for the distributional directional equation. -/
theorem distributionalDirectionalEquation_iff_weak_tests (ω : d → ℝ) (p τ : ℝ)
    (B DB V : BoundedTorusMultiplier d) (u : TorusL2 d) :
    DistributionalDirectionalEquation ω p τ B DB V u ↔
      ∀ φ dφ ddφ : TorusL2 d,
        InDirectionalGraph ω φ dφ → InDirectionalGraph ω dφ ddφ →
        directionalDistributionPairing p τ B DB V u φ dφ ddφ = 0 := by
  classical
  constructor
  · intro h φ dφ ddφ hφ hdd
    rw [directionalDistributionPairing_eq_tsum ω p τ B DB V u φ dφ ddφ hφ hdd]
    simp only [h _,sub_self,mul_zero,tsum_zero]
  · intro h n
    let φ : TorusL2 d := mFourierLp 2 n
    let k := (directionFrequency ω n : ℂ)*Complex.I
    have hk : InDirectionalGraph ω φ (k • φ) := by
      intro j
      rw [torusFourier_smul,show mFourierCoeff φ j = _ from mode_coefficient n j]
      split_ifs with hj
      · subst j
        rfl
      · simp only [mul_zero]
    have hkk : InDirectionalGraph ω (k • φ) (k • (k • φ)) := by
      intro j
      rw [torusFourier_smul,torusFourier_smul,show mFourierCoeff φ j = _ from mode_coefficient n j]
      split_ifs with hj
      · subst j
        rfl
      · simp only [mul_zero]
    have hz := h φ (k • φ) (k • (k • φ)) hk hkk
    rw [directionalDistributionPairing_eq_tsum ω p τ B DB V u φ _ _ hk hkk] at hz
    rw [tsum_eq_single n] at hz
    · have hn : mFourierCoeff φ n = 1 := by
        change mFourierCoeff (mFourierLp 2 n) n = 1
        rw [mode_coefficient]
        simp
      rw [hn,map_one,one_mul] at hz
      exact sub_eq_zero.mp hz
    · intro j hj
      have hj' : mFourierCoeff φ j = 0 := by
        change mFourierCoeff (mFourierLp 2 n) j = 0
        rw [mode_coefficient]
        simp [hj]
      rw [hj',map_zero,zero_mul]


end PeriodicAcoustic.Remark053
