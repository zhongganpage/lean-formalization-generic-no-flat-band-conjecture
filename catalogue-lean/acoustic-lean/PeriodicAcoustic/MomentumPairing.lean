import PeriodicAcoustic.FormHilbert

/-! Integration by parts for covariant momentum on the weak form domain. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- At real phase the Fourier symbol of covariant momentum is real, so the
derivative can be moved from one argument to the other in the L² pairing. -/
theorem formGraphGrad_pairing (k : Phase) (j : Fin 3) (v u : formGraph k) :
    inner ℂ (formGraphGrad k j v) (formGraphValue k u) =
      inner ℂ (formGraphValue k v) (formGraphGrad k j u) := by
  have parseval (x y : CellL2) : HasSum (fun n => conj (mFourierCoeff x n) *
      mFourierCoeff y n) (inner ℂ x y) := by
    simpa only [L2.inner_def, RCLike.inner_apply'] using hasSum_prod_mFourierCoeff x y
  have h : (fun n => conj (mFourierCoeff (formGraphGrad k j v) n) *
      mFourierCoeff (formGraphValue k u) n) =
    (fun n => conj (mFourierCoeff (formGraphValue k v) n) *
      mFourierCoeff (formGraphGrad k j u) n) := by
    funext n
    have hcoeff (w : formGraph k) : mFourierCoeff (formGraphGrad k j w) n =
      (momentum k n j : ℂ) * mFourierCoeff (formGraphValue k w) n :=
      (mem_formGraph k w.1).mp w.2 j n
    rw [hcoeff v, hcoeff u]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  have hv := parseval (formGraphGrad k j v) (formGraphValue k u)
  rw [h] at hv
  exact hv.unique (parseval (formGraphValue k v) (formGraphGrad k j u))

end PeriodicAcoustic
