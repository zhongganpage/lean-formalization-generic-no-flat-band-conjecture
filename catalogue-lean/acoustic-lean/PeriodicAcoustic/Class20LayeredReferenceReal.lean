import PeriodicAcoustic.Class20CharacteristicOval
import PeriodicAcoustic.Class20RealLayeredAnnulus
import PeriodicAcoustic.Class20JointRiccatiMean

/-! The literal analytic reference agrees with the real positive
layered norm and its characteristic period average. -/

noncomputable section

open MeasureTheory
open scoped Interval

namespace PeriodicAcoustic.Class20

theorem principalReferenceRoot_ofReal_nonneg {q : ℝ} (hq : 0 ≤ q) :
    principalReferenceRoot (q : ℂ) = (Real.sqrt q : ℂ) := by
  rcases eq_or_lt_of_le hq with hZero | hPos
  · subst q
    have h := principalReferenceRoot_square (0 : ℂ)
    have hr : principalReferenceRoot 0 = 0 := by
      rw [pow_two] at h
      exact (mul_eq_zero.mp h).elim id id
    simpa only [Complex.ofReal_zero,Real.sqrt_zero] using hr
  · let z := principalReferenceRoot (q : ℂ)
    have hLower : Real.sqrt q ≤ z.re :=
      principalReferenceRoot_sqrt_le_re _ hPos (by rw [Complex.ofReal_re])
    have hUpperNorm : ‖z‖ ≤ Real.sqrt q :=
      principalReferenceRoot_norm_le _ (by simp [Real.norm_eq_abs,abs_of_pos hPos])
    have hUpper : z.re ≤ Real.sqrt q := ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hUpperNorm
    have hRe : z.re = Real.sqrt q := le_antisymm hUpper hLower
    have hZPos : 0 < z.re := (Real.sqrt_pos.mpr hPos).trans_le hLower
    have hIm' := congrArg Complex.im (principalReferenceRoot_square (q : ℂ))
    simp only [pow_two,Complex.mul_im,Complex.ofReal_im] at hIm'
    have hIm : z.im = 0 := by
      have hProd : z.re*z.im = 0 := by linarith only [hIm']
      exact (mul_eq_zero.mp hProd).resolve_left hZPos.ne'
    exact Complex.ext (by simpa only [Complex.ofReal_re] using hRe) (by
      simpa only [Complex.ofReal_im] using hIm)

theorem layeredQuadratic_real_symmetric
    (G : ℂ → Fin 2 → Fin 2 → ℂ) (a b c : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ)
    (h00 : G (t : ℂ) 0 0 = (a t : ℂ)) (h01 : G (t : ℂ) 0 1 = (b t : ℂ))
    (h10 : G (t : ℂ) 1 0 = (b t : ℂ)) (h11 : G (t : ℂ) 1 1 = (c t : ℂ)) :
    layeredQuadratic G ((t : ℂ), realLayeredMomentum ![x.1,x.2]) =
      (transverseQuadratic (a t) (b t) (c t) x : ℂ) := by
  simp [layeredQuadratic,realLayeredMomentum,Fin.sum_univ_two,h00,h01,h10,h11,transverseQuadratic]
  ring

/-- The actual complex reference average restricted to a real
transverse momentum is precisely the real averaged optical norm. -/
theorem jointAxialMean_layeredReference_eq_averagedTransverseNorm
    (G : ℂ → Fin 2 → Fin 2 → ℂ) (hGP : Function.Periodic G 1)
    (a b c : ℝ → ℝ)
    (h00 : ∀ t : ℝ, G (t : ℂ) 0 0 = (a t : ℂ))
    (h01 : ∀ t : ℝ, G (t : ℂ) 0 1 = (b t : ℂ))
    (h10 : ∀ t : ℝ, G (t : ℂ) 1 0 = (b t : ℂ))
    (h11 : ∀ t : ℝ, G (t : ℂ) 1 1 = (c t : ℂ))
    (hQ : ∀ t : ℝ, ∀ x : ℝ × ℝ, 0 ≤ transverseQuadratic (a t) (b t) (c t) x)
    (x : ℝ × ℝ) (t : ℝ) :
    jointAxialMean axialUnit (fun y => principalReferenceRoot (layeredQuadratic G y))
      ((t : ℂ), realLayeredMomentum ![x.1,x.2]) =
      (averagedTransverseNorm a b c x : ℂ) := by
  let F := fun y => principalReferenceRoot (layeredQuadratic G y)
  let X : ℂ × LayeredMomentum := (0,realLayeredMomentum ![x.1,x.2])
  have hXP : X+(t : ℂ) • axialUnit = ((t : ℂ), realLayeredMomentum ![x.1,x.2]) := by
    simp [X,axialUnit]
  have hPer : Function.Periodic F axialUnit := fun y =>
    congrArg principalReferenceRoot (periodic_layeredQuadratic hGP y)
  change jointAxialMean axialUnit F ((t : ℂ), realLayeredMomentum ![x.1,x.2]) = _
  rw [← hXP,jointAxialMean_axialShift (U := Set.univ) (fun _ _ _ => Set.mem_univ _)
    (fun y _ => hPer y) (Set.mem_univ X)]
  calc
    _ = ∫ s in (0 : ℝ)..1, (Real.sqrt (transverseQuadratic (a s) (b s) (c s) x) : ℂ) := by
      unfold jointAxialMean
      apply intervalIntegral.integral_congr
      intro s _
      have he : X+(s : ℂ) • axialUnit = ((s : ℂ), realLayeredMomentum ![x.1,x.2]) := by
        simp [X,axialUnit]
      change F (X+(s : ℂ) • axialUnit) = _
      rw [he]
      change principalReferenceRoot (layeredQuadratic G ((s : ℂ), realLayeredMomentum ![x.1,x.2])) = _
      rw [layeredQuadratic_real_symmetric G a b c s x (h00 s) (h01 s) (h10 s) (h11 s)]
      exact principalReferenceRoot_ofReal_nonneg (hQ s x)
    _ = _ := by
      simp only [averagedTransverseNorm,intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact integral_ofReal (𝕜 := ℂ)

end PeriodicAcoustic.Class20
