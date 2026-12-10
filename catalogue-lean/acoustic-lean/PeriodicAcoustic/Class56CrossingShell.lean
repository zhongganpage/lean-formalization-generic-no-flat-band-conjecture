import PeriodicAcoustic.Class56CrossingSupport

/-! The normalized Class 56 free shell has the same labels as the
physical shell, and the corrected crossings vanish on its compression. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class56

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Rescaling both the reciprocal lattice and the phase by \(2\pi\)
multiplies the free transverse energy by \(4\pi^2\). -/
theorem freeTransverseEnergy_physical_scale (G : Matrix (Fin 2) (Fin 2) ℝ)
    (β : TransversePhase) (m : TransverseIndex) :
    freeTransverseEnergy G (2*Real.pi) (fun j => 2*Real.pi*β j) m =
      physicalScale * freeTransverseEnergy G 1 β m := by
  have hMomentum (j : Fin 2) :
      ((fun i => 2*Real.pi*β i) + transverseLatticeShift (2*Real.pi) m) j =
        (2*Real.pi) * ((β + transverseLatticeShift 1 m) j) := by
    simp only [Pi.add_apply, transverseLatticeShift, one_mul]
    ring
  unfold freeTransverseEnergy transverseQuadratic physicalScale
  simp_rw [hMomentum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- In the normalized and physical energy units the shell retains exactly
the same transverse Fourier labels. -/
theorem freeTransverseShell_physical_scale (G : Matrix (Fin 2) (Fin 2) ℝ)
    (e L : ℝ) (β : TransversePhase) :
    freeTransverseShell G (2*Real.pi) (physicalScale*e) (physicalScale*L)
      (fun j => 2*Real.pi*β j) = freeTransverseShell G 1 e L β := by
  ext m
  change |freeTransverseEnergy G (2*Real.pi) (fun j => 2*Real.pi*β j) m - physicalScale*e| ≤
    physicalScale*L ↔ |freeTransverseEnergy G 1 β m-e| ≤ L
  rw [freeTransverseEnergy_physical_scale, ← mul_sub, abs_mul, abs_of_pos physicalScale_pos]
  exact ⟨fun h => le_of_mul_le_mul_left h physicalScale_pos,
    fun h => mul_le_mul_of_nonneg_left h physicalScale_pos.le⟩

/-- The physical profile with the restored mean removed is continuous. -/
theorem crossingProfile_continuous : Continuous crossingProfile := by
  have h₀ : Continuous (fun y : TransverseCell => fourier 1 (y 0)) :=
    (fourier 1).continuous.comp (continuous_apply 0)
  have h₁ : Continuous (fun y : TransverseCell => fourier 1 (y 1)) :=
    (fourier 1).continuous.comp (continuous_apply 1)
  have h₀₁ : Continuous (fun y : TransverseCell => fourier 1 (y 0)*fourier 1 (y 1)) :=
    h₀.mul h₁
  have hReal₀ := Complex.continuous_re.comp h₀
  have hReal₀₁ := Complex.continuous_re.comp h₀₁
  unfold crossingProfile
  apply Class48.twoHarmonicProfile_continuous
  · exact (continuous_const.add (continuous_const.mul (continuous_const.sub hReal₀))).add
      (continuous_const.mul (continuous_const.sub hReal₀₁))
  · exact ((Complex.continuous_ofReal.comp (continuous_const.sub hReal₀)).mul
      ((continuous_const.mul h₀).sub (continuous_const.mul h₀₁))).add continuous_const
  · exact continuous_const.mul h₁

/-- The corrected crossing profile has zero physical shell compression
whenever the five normalized contact displacements are avoided. -/
theorem crossingProfile_shellCompression_eq_zero
    (e : ℝ) (β : TransversePhase)
    (hContacts : ∀ q ∈ contactShifts, ∀ m : TransverseIndex,
      m ∈ freeTransverseShell 1 1 e shellHalfWidth β →
        m+q ∉ freeTransverseShell 1 1 e shellHalfWidth β)
    (s : ℂ) (rows : Finset ℤ) (D : Finset (ℤ × ℤ))
    (hOff : ∀ edge ∈ D, edge.1 ≠ edge.2) :
    let χ := constantFiniteHopShellProjection 1 (physicalScale*e) (physicalScale*shellHalfWidth)
      (fun j => 2*Real.pi*β j) 0 rows
    χ.comp ((finiteAxialBridge crossingProfile crossingProfile_continuous s D).comp χ) = 0 := by
  have hPhase (r : ℤ) :
      shiftedTransversePhase (fun j => 2*Real.pi*β j) 0 r = fun j => 2*Real.pi*β j := by
    funext j
    simp [shiftedTransversePhase]
  apply constantFiniteHop_finiteAxialBridge_shellCompression_eq_zero crossingProfile
    crossingProfile_continuous s 1 (physicalScale*e) (physicalScale*shellHalfWidth)
    (fun j => 2*Real.pi*β j) 0 rows D (fun _ => signedContactShifts)
  · intro edge he q hq
    exact crossingProfile_coeff_zero_of_not_mem (edge.2-edge.1)
      (sub_ne_zero.mpr (hOff edge he).symm) q hq
  · intro edge _ q hq m
    rw [hPhase edge.1, hPhase edge.2, freeTransverseShell_physical_scale]
    exact signedContacts_avoid_of_contacts_avoid hContacts q hq m

end PeriodicAcoustic.Class56

