import PeriodicAcoustic.Class40ScaleNormalization
import PeriodicAcoustic.Class35ShearHarmonic
import PeriodicAcoustic.Class48FrozenProfile

/-! A periodic closed-slope shear preserves both coefficient bounds
in the Class 48 degree-two axial profile. -/

noncomputable section

open Set UnitAddTorus

namespace PeriodicAcoustic.Class48

open Class35 Class37 Class40 Class43

private theorem twoHarmonicProfile_eq_add (a : TransverseCell → ℝ)
    (β₁ β₂ : TransverseCell → ℂ) :
    twoHarmonicProfile a β₁ β₂ = axialHarmonicProfile 1 a β₁ + axialHarmonicProfile 2 0 β₂ := by
  funext x
  simp only [twoHarmonicProfile,axialHarmonicProfile,Pi.add_apply,Pi.zero_apply,Complex.add_re,zero_add]
  ring

/-- Pullback by the marked axial shear changes the two harmonics by the
corresponding unit complex characters at their exact indices. -/
theorem transportedAxialProfile_twoHarmonicProfile
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (a : TransverseCell → ℝ) (β₁ β₂ : TransverseCell → ℂ) :
    transportedAxialProfile (twoHarmonicProfile a β₁ β₂) ψ =
      twoHarmonicProfile a (transportedHarmonicCoefficient 1 ψ β₁)
        (transportedHarmonicCoefficient 2 ψ β₂) := by
  rw [twoHarmonicProfile_eq_add,twoHarmonicProfile_eq_add]
  change transportedAxialProfile (axialHarmonicProfile 1 a β₁) ψ+
      transportedAxialProfile (axialHarmonicProfile 2 0 β₂) ψ = _
  simp only [transportedAxialProfile_axialHarmonicProfile hp]

/-- Scaling the axial block by a positive constant can be handled by
testing the unscaled profile at reciprocal transverse strength and
dividing the energy by the same constant. -/
theorem noFlatOn_smulAxial_of_reciprocalTransverse
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : TransversePhase) (ψ : Cell → ℝ) {R : ℝ} (hR : 0 < R)
    (h : NoFlatOn (closedSlopeField α (scaleTransverseTensor G R⁻¹) c ψ) univ) :
    NoFlatOn (closedSlopeField (fun x => R*α x) G c ψ) univ := by
  have hG : scaleTransverseTensor (scaleTransverseTensor G R⁻¹) R = G := by
    funext y i j
    simp only [scaleTransverseTensor,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
  have hα : (fun x => R⁻¹*(R*α x)) = α := by
    funext x
    simp only [← mul_assoc,inv_mul_cancel₀ hR.ne',one_mul]
  intro E _
  obtain ⟨k,hk⟩ := h (E/R) (mem_univ _)
  have he := closedSlopeField_scaleTransverse_present_iff (fun x => R*α x)
    (scaleTransverseTensor G R⁻¹) c ψ hR.ne' k E
  rw [hG,hα] at he
  exact ⟨k,fun hp => hk (he.mp hp)⟩

end PeriodicAcoustic.Class48
