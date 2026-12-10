import PeriodicAcoustic.Class45CompensatedWinding
import PeriodicAcoustic.Class37StrongTransverse

/-! The differentiated envelope in the compensated channel comparison
uses only its last-coordinate derivative and the bounded residual phase. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class45

attribute [local instance] circleHaarMeasureSpace

/-- The weak product-rule correction to the transported last derivative. -/
def compensatedEnvelopeRemainder (h : Cell → ℂ) (hs : SmoothPeriodicScalar h)
    (δ : ℝ) : CellL2 →L[ℂ] CellL2 :=
  smoothL2Mul (scalarMomentum 2 h) (smooth_scalarMomentum hs 2) +
    (δ : ℂ) • smoothL2Mul h hs

/-- The full wound weak derivative, with its bounded residual separated
from the physical source covariant derivative. -/
theorem exists_compensatedEnvelopeGraph
    (k l : Phase) (r s : ℤ) (h : Cell → ℂ) (hs : SmoothPeriodicScalar h) :
    ∃ G : formGraph k →L[ℂ] formGraph l, ∀ u : formGraph k,
      let C := characterL2Mul ![0,r,s]
      let H := smoothL2Mul h hs
      let δ := l 2-k 2+2*Real.pi*s
      formGraphValue l (G u) = H (C (formGraphValue k u)) ∧
      formGraphGrad l 2 (G u) =
        H (C (formGraphGrad k 2 u)) +
          compensatedEnvelopeRemainder h hs δ (C (formGraphValue k u)) := by
  obtain ⟨U,hU⟩ := exists_smoothGraphMultiplier l h hs
  let W : formGraph k →L[ℂ] formGraph l :=
    (formGraphShift k l).toContinuousLinearMap.comp (characterGraphMul k ![0,r,s])
  refine ⟨U.comp W,fun u => ?_⟩
  change formGraphValue l (U (compensatedGraphTransfer k l r s u)) = _ ∧
    formGraphGrad l 2 (U (compensatedGraphTransfer k l r s u)) = _
  constructor
  · rw [hU.value,compensatedGraphTransfer_value]
  · rw [hU.grad,compensatedGraphTransfer_last_grad,compensatedGraphTransfer_value,
      map_add,map_smul,compensatedEnvelopeRemainder,add_apply,smul_apply]
    abel

/-- An operator norm bound for the full weak correction. -/
theorem compensatedEnvelopeRemainder_norm_le
    (h : Cell → ℂ) (hs : SmoothPeriodicScalar h) (δ : ℝ) {H D : ℝ}
    (hH : ∀ x, ‖h x‖ ≤ H) (hD : ∀ x, ‖scalarMomentum 2 h x‖ ≤ D) :
    ‖compensatedEnvelopeRemainder h hs δ‖ ≤ D + |δ| * H := by
  rw [compensatedEnvelopeRemainder]
  have hH0 := (norm_nonneg _).trans (hH 0)
  have hD0 := (norm_nonneg _).trans (hD 0)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add
    (Class37.smoothL2Mul_opNorm_le_of_pointwise _ _ hD0 hD)
    (mul_le_mul_of_nonneg_left
      (Class37.smoothL2Mul_opNorm_le_of_pointwise _ _ hH0 hH) (abs_nonneg _))

/-- The last-coordinate product rule for the second fast circle's
character keeps its exact integer momentum. -/
theorem scalarMomentum_lastModulated (h : Cell → ℂ) (hs : SmoothPeriodicScalar h)
    (n : ℤ) (x : Cell) :
    scalarMomentum 2 (fun y => h y*mFourier ![0,0,n] y) x =
      (scalarMomentum 2 h x+((2*Real.pi*n : ℝ) : ℂ)*h x)*mFourier ![0,0,n] x := by
  have hp := ((hs.hasDerivAt_translate x 2 0).mul
    (wave_translation_deriv (![0,0,n]) 2 x 0)).deriv
  change coordinateDeriv 2 (fun y => h y*mFourier ![0,0,n] y) x = _ at hp
  simp only [coordinateShift_zero,add_zero] at hp
  rw [scalarMomentum,hp]
  change -Complex.I*(coordinateDeriv 2 h x*mFourier ![0,0,n] x+
    h x*(((2*Real.pi*n : ℝ) : ℂ)*Complex.I*mFourier ![0,0,n] x)) = _
  simp only [scalarMomentum]
  linear_combination -((2*Real.pi*n : ℝ) : ℂ)*h x*mFourier ![0,0,n] x*Complex.I_sq

/-- A second winding of degree M costs at most a linear factor in the
last-coordinate derivative of the compensated envelope. -/
theorem scalarMomentum_lastModulated_norm_le (h : Cell → ℂ) (hs : SmoothPeriodicScalar h)
    (M : ℕ) (j : ℤ) (x : Cell) {H D : ℝ}
    (hH : ‖h x‖ ≤ H) (hD : ‖scalarMomentum 2 h x‖ ≤ D) :
    ‖scalarMomentum 2 (fun y => h y*mFourier ![0,0,(M:ℤ)*j] y) x‖ ≤
      D + 2*Real.pi*(M:ℝ) * |(j:ℝ)| * H := by
  rw [scalarMomentum_lastModulated h hs,norm_mul]
  have hm : ‖mFourier ![0,0,(M:ℤ)*j] x‖ ≤ 1 :=
    ((mFourier _).norm_coe_le_norm x).trans_eq mFourier_norm
  refine (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans ?_
  rw [mul_one]
  refine (norm_add_le _ _).trans ?_
  have hfreq : ‖((2*Real.pi*((M:ℤ)*j : ℤ) : ℝ) : ℂ)‖ =
      2*Real.pi*(M:ℝ) * |(j:ℝ)| := by
    rw [Complex.norm_real,Real.norm_eq_abs,Int.cast_mul,Int.cast_natCast,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M)]
    ring
  rw [norm_mul,hfreq]
  exact add_le_add hD (mul_le_mul_of_nonneg_left hH (by positivity))

end PeriodicAcoustic.Class45

