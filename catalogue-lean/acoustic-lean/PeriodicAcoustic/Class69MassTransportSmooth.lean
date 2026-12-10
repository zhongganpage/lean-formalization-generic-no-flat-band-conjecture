import PeriodicAcoustic.Class69MassTransportEllipticity

/-! Smoothness of the actual unweighted field produced by the positive
Jacobian change of variables. -/

noncomputable section

open scoped ContDiff BigOperators Matrix

namespace PeriodicAcoustic.Class69

theorem massTransportedField_smooth (δ ε : Fin 3 → Cell → ℝ)
    (hδ : SmoothDisplacement δ) (hε : SmoothDisplacement ε)
    (B : Field) (hB : ∀ i j, ContDiff ℝ ∞ ((fun x => B x i j) ∘ torusProjection))
    (ρ : Cell → ℝ) (hρ : ContDiff ℝ ∞ (ρ ∘ torusProjection)) (hpos : ∀ x, 0 < ρ x)
    (i j : Fin 3) :
    ContDiff ℝ ∞ ((fun x => massTransportedField δ ε B ρ x i j) ∘ torusProjection) := by
  let X (y : Phase) := torusProjection (displacementLift ε y)
  have hM (r s : Fin 3) :
      ContDiff ℝ ∞ (fun y : Phase => displacementMatrix δ (torusProjection y) r s) := by
    have hc := (hδ.complex_coord r).coordinateDerivative s
    rw [coordinateDeriv_ofReal _ (hδ.complex_coord r)] at hc
    exact contDiff_const.add (Complex.reCLM.contDiff.comp hc)
  have hR : ContDiff ℝ ∞ (fun y => (ρ (X y))⁻¹) :=
    (hρ.comp hε.lift).inv (fun y => (hpos (X y)).ne')
  have hA (r s : Fin 3) : ContDiff ℝ ∞ (fun y => displacementMatrix δ (X y) r s) :=
    (hM r s).comp hε.lift
  have hS (r s : Fin 3) : ContDiff ℝ ∞ (fun y => B (X y) r s) :=
    (hB r s).comp hε.lift
  change ContDiff ℝ ∞ (fun y : Phase => massTransportedField δ ε B ρ (torusProjection y) i j)
  simp only [massTransportedField,← displacementLift_descends]
  change ContDiff ℝ ∞ (fun y : Phase => (ρ (X y))⁻¹ *
    ((Matrix.of (displacementMatrix δ (X y)) * Matrix.of (B (X y)) *
      (Matrix.of (displacementMatrix δ (X y)))ᵀ) i j))
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
  exact hR.mul (ContDiff.sum (fun r _ => (ContDiff.sum (fun s _ => (hA i s).mul (hS s r))).mul (hA j r)))

end PeriodicAcoustic.Class69

