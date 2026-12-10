import PeriodicAcoustic.Class37LayeredWeakTransport
import PeriodicAcoustic.Class37VariableTransversePanel

/-! A volume-preserving periodic transverse change of coordinates gives
the same Bloch spectrum at each real phase and hence preserves the thin-band
areas used in Class 36. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem presentWithPotential_negative_energy_iff (A : Field) (ρ : Cell → ℝ)
    (hρ : BoundedPotential ρ) (hunit : ∀ x, ρ x = 1) (k : Phase) (E : ℝ) :
    PresentWithPotential A (-(E : ℂ) • potentialOperator ρ hρ) k 0 ↔ Present A k E := by
  have hM (u : CellL2) : potentialOperator ρ hρ u = u := by
    apply Lp.ext
    filter_upwards [potentialOperator_ae ρ hρ u] with x hx
    simp only [hx,hunit x,Complex.ofReal_one,one_mul]
  simp only [PresentWithPotential, Present, smul_apply, hM,
    inner_smul_right, neg_mul, Complex.ofReal_zero, zero_mul]
  simp only [← sub_eq_add_neg, sub_eq_zero]

/-- A smooth invertible periodic displacement of the transverse torus whose
absolute Jacobian determinant is one preserves the transverse weak fibre at
the same phase. The transformed principal tensor is the Jacobian congruence. -/
theorem transverseWeakPresent_iff_of_volumeChart
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hvol : ∀ y, |Matrix.det (transverseDisplacementMatrix η y)| = 1)
    (G H : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (hGc : ∀ i j, Continuous fun y => G y i j) (hHc : ∀ i j, Continuous fun y => H y i j)
    (hGsym : ∀ y i j, G y i j = G y j i) (hHsym : ∀ y i j, H y i j = H y j i)
    (hG₀ : ∀ y (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j))
    (hH₀ : ∀ y (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, H y i j*(z i*z j))
    (hmetric : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η (transverseTorusProjection y) i p *
      G (transverseTorusProjection y) p r * transverseDisplacementMatrix η (transverseTorusProjection y) j r) =
      H (transverseTorusProjection (transverseDisplacementLift η y)) i j)
    (b : TransversePhase) (E : ℝ) : TransverseWeakPresent G b E ↔ TransverseWeakPresent H b E := by
  let d := (2*Real.pi)^2
  have hd : 0 < d := by dsimp only [d]; positivity
  let a := (|E|+1)/d
  have ha : 0 < a := div_pos (by positivity) hd
  have hE : E < a*(2*Real.pi)^2 := by
    change E < (|E|+1)/d*d
    rw [div_mul_cancel₀ _ hd.ne']
    linarith only [le_abs_self E]
  have hpadG := (stationaryField_present_iff_transverse_below (fun _ => a) G b 0 continuous_const
    (fun _ => ha.le) hGc hGsym hG₀ (axialSliceThreshold_ge continuous_const ha.le (fun _ => le_rfl)) hE).trans
      (transversePresent_iff_transverseWeakPresent G hGc b E)
  have hpadH := (stationaryField_present_iff_transverse_below (fun _ => a) H b 0 continuous_const
    (fun _ => ha.le) hHc hHsym hH₀ (axialSliceThreshold_ge continuous_const ha.le (fun _ => le_rfl)) hE).trans
      (transversePresent_iff_transverseWeakPresent H hHc b E)
  obtain ⟨hρ,htransport⟩ := transverseProductDisplacement_present_iff_variable_weighted η ζ hη hζ hl hr G H hmetric a
  let ρ := displacementJacobian (transverseProductDisplacement ζ)
  have hunit (x : Cell) : ρ x = 1 := by
    have h := inverse_displacement_jacobian (transverseProductDisplacement_smooth ζ hζ)
      (transverseProductDisplacement_smooth η hη) (transverseProductDisplacement_leftInverse ζ η hr) x
    rw [transverseProductDisplacement_jacobian η, hvol, mul_one] at h
    exact h
  have hfield : (fun x i j => ρ x * paddedTransverseMatrix a (H (transversePoint x)) i j) =
      stationaryField (fun _ => a) H 0 := by
    funext x i j
    rw [hunit x, one_mul]
    rfl
  have hT := htransport E (linkedPhase b 0 0)
  change Present _ _ _ ↔ PresentWithPotential (fun x i j => ρ x * paddedTransverseMatrix a (H (transversePoint x)) i j) _ _ _ at hT
  rw [hfield] at hT
  exact hpadG.symm.trans (hT.trans ((presentWithPotential_negative_energy_iff _ ρ hρ hunit _ E).trans hpadH))

/-- Fibrewise spectral equivalence at the same phase preserves every
transverse thin-band set, including its area. -/
theorem uniformTransverseThinBand_iff_of_samePhase_spectral_equivalence
    (G H : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (h : ∀ b E, TransverseWeakPresent G b E ↔ TransverseWeakPresent H b E) :
    UniformTransverseThinBand G ↔ UniformTransverseThinBand H := by
  have heq (e δ : ℝ) :
      {b ∈ transversePhaseBox (2*Real.pi) | ∃ E : ℝ, |E-e| < δ ∧ TransverseWeakPresent G b E} =
      {b ∈ transversePhaseBox (2*Real.pi) | ∃ E : ℝ, |E-e| < δ ∧ TransverseWeakPresent H b E} := by
    ext b
    simp only [Set.mem_ofPred_eq,h]
  unfold UniformTransverseThinBand
  simp only [heq]

/-- A uniform transverse omission radius is invariant under same-phase
spectral equivalence. The radius, phases, and energies are unchanged. -/
theorem transverseUniformGap_iff_of_samePhase_spectral_equivalence
    (G H : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (h : ∀ b E, TransverseWeakPresent G b E ↔ TransverseWeakPresent H b E) (g : ℝ) :
    (∀ E : ℝ, ∃ b, ∀ F : ℝ, |F-E| < g → ¬ TransverseWeakPresent G b F) ↔
      ∀ E : ℝ, ∃ b, ∀ F : ℝ, |F-E| < g → ¬ TransverseWeakPresent H b F := by
  simp only [h]

end PeriodicAcoustic.Class37
