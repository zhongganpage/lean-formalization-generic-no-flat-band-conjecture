import PeriodicAcoustic.ScalarConductivity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The real spectrum of a continuous periodic multiplication operator is
the full range of the multiplier. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance : (volume : Measure UnitAddCircle).IsOpenPosMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsOpenPosMeasure

private theorem potential_shift_ae (V : C(Cell, ℝ)) (E : ℝ) (u : CellL2) :
    ∀ᵐ x : Cell ∂volume,
      (algebraMap ℝ (CellL2 →L[ℂ] CellL2) E -
          potentialOperator V (continuous_boundedPotential V.continuous)) u x = (↑(E - V x) : ℂ) * u x := by
  let W := potentialOperator V (continuous_boundedPotential V.continuous)
  change ∀ᵐ x : Cell ∂volume, (algebraMap ℝ (CellL2 →L[ℂ] CellL2) E - W) u x = _
  simp only [Algebra.algebraMap_eq_smul_one, sub_apply, smul_apply, one_apply_eq_self]
  filter_upwards [Lp.coeFn_sub (E • u) (W u), Lp.coeFn_smul E u,
    potentialOperator_ae V (continuous_boundedPotential V.continuous) u] with x hx hE hV
  rw [hx, Pi.sub_apply, hE, hV, Pi.smul_apply, Complex.real_smul, Complex.ofReal_sub, sub_mul]

/-- The real spectrum of the physical bounded operator consists exactly
of the values of its continuous torus profile. -/
theorem realSpectrum_continuousPotential_eq_range (V : C(Cell, ℝ)) :
    spectrum ℝ (potentialOperator V (continuous_boundedPotential V.continuous)) = range V := by
  classical
  ext E
  let X := algebraMap ℝ (CellL2 →L[ℂ] CellL2) E -
    potentialOperator V (continuous_boundedPotential V.continuous)
  have hX (u : CellL2) : ∀ᵐ x : Cell ∂volume, X u x = (↑(E - V x) : ℂ) * u x :=
    potential_shift_ae V E u
  constructor
  · contrapose!
    intro hE
    have hne (x : Cell) : E - V x ≠ 0 := fun hx => hE ⟨x, (sub_eq_zero.mp hx).symm⟩
    let R : C(Cell, ℝ) := ⟨fun x => (E - V x)⁻¹, (continuous_const.sub V.continuous).inv₀ hne⟩
    let Y := potentialOperator R (continuous_boundedPotential R.continuous)
    have hY (u : CellL2) : ∀ᵐ x : Cell ∂volume, Y u x = (↑((E - V x)⁻¹) : ℂ) * u x :=
      potentialOperator_ae R (continuous_boundedPotential R.continuous) u
    have hXY : X * Y = 1 := by
      ext u : 1
      apply Lp.ext
      change ∀ᵐ x : Cell ∂volume, X (Y u) x = u x
      filter_upwards [hX (Y u), hY u] with x hx hy
      rw [hx, hy, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hne x), Complex.ofReal_one, one_mul]
    have hYX : Y * X = 1 := by
      ext u : 1
      apply Lp.ext
      change ∀ᵐ x : Cell ∂volume, Y (X u) x = u x
      filter_upwards [hY (X u), hX u] with x hy hx
      rw [hy, hx, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hne x), Complex.ofReal_one, one_mul]
    exact spectrum.notMem_iff.mpr ⟨⟨X, Y, hXY, hYX⟩, rfl⟩
  · rintro ⟨x₀, hx₀⟩ hE
    change IsUnit X at hE
    obtain ⟨U, hU⟩ := hE
    let B : CellL2 →L[ℂ] CellL2 := ↑U⁻¹
    have hBX : B * X = 1 := by rw [← hU]; exact U.inv_mul
    let ε := 1 / (2 * (‖B‖ + 1))
    have hε : 0 < ε := by dsimp [ε]; positivity
    let S := {x : Cell | |E - V x| < ε}
    have hS : IsOpen S := isOpen_lt ((continuous_const.sub V.continuous).abs) continuous_const
    have hS₀ : x₀ ∈ S := by simp [S, hx₀, hε]
    have hSpos := hS.measure_pos (μ := (volume : Measure Cell)) ⟨x₀, hS₀⟩
    let u : CellL2 := indicatorConstLp 2 hS.measurableSet (measure_ne_top volume S) (1 : ℂ)
    have hu : 0 < ‖u‖ := by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
      have hvol := ENNReal.toReal_pos hSpos.ne' (measure_ne_top volume S)
      simp only [norm_one, one_mul]
      exact Real.rpow_pos_of_pos hvol _
    have hsmall : ‖X u‖ ≤ ε * ‖u‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hX u, indicatorConstLp_coeFn (p := 2)
        (hs := hS.measurableSet) (hμs := measure_ne_top volume S) (c := (1 : ℂ))] with x hxu hux
      change ‖X u x‖ ≤ ε * ‖u x‖
      rw [hxu, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hx : x ∈ S
      · exact mul_le_mul_of_nonneg_right (show |E - V x| ≤ ε from hx.le) (norm_nonneg _)
      · simp only [u, hux, Set.indicator_of_notMem hx, norm_zero, mul_zero, le_refl]
    have hbig : ‖u‖ ≤ ‖B‖ * ‖X u‖ := by
      calc
        ‖u‖ = ‖B (X u)‖ := by
          rw [show B (X u) = (B * X) u from rfl, hBX, one_apply_eq_self]
        _ ≤ ‖B‖ * ‖X u‖ := B.le_opNorm _
    have hBε : ‖B‖ * ε < 1 := by
      have hden : 0 < 2 * (‖B‖ + 1) := by positivity
      dsimp [ε]
      rw [mul_one_div, div_lt_iff₀ hden, one_mul]
      linarith only [norm_nonneg B]
    have hle : ‖u‖ ≤ (‖B‖ * ε) * ‖u‖ := by
      rw [mul_assoc]
      exact hbig.trans (mul_le_mul_of_nonneg_left hsmall (norm_nonneg _))
    exact (not_lt_of_ge hle) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hBε hu)

end PeriodicAcoustic
