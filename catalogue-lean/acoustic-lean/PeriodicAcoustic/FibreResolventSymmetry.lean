import PeriodicAcoustic.FibreResolvent
import PeriodicAcoustic.ComplexFourierRows

/-! The physical compact solution operator is self-adjoint and injective for
a real symmetric uniformly elliptic conductivity. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem fibreResolvent_isSelfAdjoint (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (k : Phase) : IsSelfAdjoint (fibreResolvent A hA a ha hell k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  obtain ⟨u, hu, hfu⟩ := fibreResolvent_weak_equation A hA a ha hell k f
  obtain ⟨v, hv, hgv⟩ := fibreResolvent_weak_equation A hA a ha hell k g
  have h := congrArg (conj : ℂ → ℂ) (hfu v)
  rw [map_add, Inertia.weakForm_conjugate hs, inner_conj_symm, inner_conj_symm] at h
  change inner ℂ (fibreResolvent A hA a ha hell k f) g =
    inner ℂ f (fibreResolvent A hA a ha hell k g)
  rw [← hu, ← hv]
  exact (hgv u).symm.trans h

theorem fibreResolvent_injective (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) : Function.Injective (fibreResolvent A hA a ha hell k) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  let V := formGraphValue 0
  let J := referenceFibreInverse A hA a ha hell k
  change V (J (V.adjoint f)) = 0 at hf
  have h := formGraph_zero_of_value_zero 0 (J (V.adjoint f)) hf
  have hAdj : V.adjoint f = 0 := J.injective (h.trans J.map_zero.symm)
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  have htest : inner ℂ (V (fourierGraphMode n)) f = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hAdj, inner_zero_right]
  change inner ℂ (formGraphValue 0 (fourierGraphMode n)) f = 0 at htest
  rw [fourierGraphMode_value, ← HilbertBasis.repr_apply_apply] at htest
  simpa only [map_zero, lp.coeFn_zero, Pi.zero_apply] using htest

theorem fibreResolvent_re_inner_nonneg (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) (f : CellL2) :
    0 ≤ (inner ℂ f (fibreResolvent A hA a ha hell k f)).re := by
  obtain ⟨u, hu, hw⟩ := fibreResolvent_weak_equation A hA a ha hell k f
  have h := congrArg Complex.re (hw u)
  rw [Complex.add_re] at h
  rw [← hu, ← inner_conj_symm f u.val, Complex.conj_re, ← h]
  have hform := weakForm_floor hA hell u
  have hkin : 0 ≤ kinetic k (mFourierCoeff u.val) :=
    tsum_nonneg fun n => mul_nonneg (modeWeight_nonneg k n) (sq_nonneg _)
  exact add_nonneg ((mul_nonneg ha.le hkin).trans hform) (inner_self_nonneg (𝕜 := ℂ))

end PeriodicAcoustic
