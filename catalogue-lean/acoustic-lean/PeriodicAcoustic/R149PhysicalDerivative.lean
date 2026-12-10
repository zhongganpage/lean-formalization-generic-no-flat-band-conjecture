import PeriodicAcoustic.Class43CrossingRank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! First-derivative escape for the actual physical weak fibre. -/

noncomputable section

open Filter
open scoped InnerProductSpace Matrix Topology

namespace PeriodicAcoustic.Remark149

open Class43

/-- Any basis of the full weak eigenspace can be used to compute its
compressed derivative by differentiated physical weak-form pairings. -/
theorem eventually_omits_of_full_derivative_matrix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (k d : Phase)
    (b : Module.Basis ι ℂ (formPencil A hA E k).ker)
    (D : Matrix ι ι ℂ)
    (hD : ∀ i j, HasDerivAt (fun s : ℝ =>
      weakForm A (fibreChart (k+s • d) (b i)) (fibreChart (k+s • d) (b j))) (D i j) 0)
    (hinvert : D.det ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ¬ Present A (k+s • d) E := by
  classical
  let T := formPencilCrossingDerivative A hA E k d
  have hentry (i j : ι) : D i j = inner ℂ (b i) (T (b j)) :=
    (hD i j).unique (hasDerivAt_weakForm_crossing_pairing A hA E k d (b i) (b j))
  refine eventually_not_present_of_injective_crossingDerivative A hA hsym a ha hell E k d ?_
  apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective T.toLinearMap)
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  have hTu : T u = 0 := hu
  have hrepr : (∑ j : ι, b.repr u j • b j) = u := b.sum_repr u
  have hzero : D.mulVec (b.repr u) = 0 := by
    ext i
    change ∑ j, D i j * b.repr u j = 0
    simp only [hentry, mul_comm (inner ℂ _ _)]
    simp_rw [← inner_smul_right, ← map_smul, ← inner_sum, ← map_sum]
    rw [hrepr, hTu]
    change inner ℂ (b i : formGraph 0) (0 : formGraph 0) = 0
    exact inner_zero_right _
  have hUnit : IsUnit D := (Matrix.isUnit_iff_isUnit_det (A := D)).mpr (isUnit_iff_ne_zero.mpr hinvert)
  have hcoeff : (b.repr u : ι → ℂ) = 0 :=
    Matrix.mulVec_injective_iff_isUnit.mpr hUnit (hzero.trans (Matrix.mulVec_zero D).symm)
  rw [← hrepr]
  simp [hcoeff]

end PeriodicAcoustic.Remark149
