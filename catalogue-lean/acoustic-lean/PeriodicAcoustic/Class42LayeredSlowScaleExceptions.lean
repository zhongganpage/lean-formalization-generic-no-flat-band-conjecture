import PeriodicAcoustic.Class42LayeredSlowFiniteEnergies
import PeriodicAcoustic.Class40ScaleNormalization

/-! Axial-norm stability for the slow profiles gives local high-energy
control under transverse scaling and hence finitely many exceptions
on every compact interval of positive strengths. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class42

open Class35 Class37 Class39 Class40 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem closedSlopeField_zeroSlope_zeroShear
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ) :
    closedSlopeField α G 0 0 = stationaryField α G 0 := by
  funext x
  have hzero : (fun j : Fin 2 => (0 : TransversePhase) j +
      realCoordinateDeriv j.succ (0 : Cell → ℝ) x) = 0 := by
    funext j
    simp [realCoordinateDeriv]
  rw [closedSlopeField,hzero]

/-- Around every positive transverse scale, a common upper energy
threshold gives omission for the smooth layered slow profile. -/
theorem layeredCoupledSlow_transverseScale_locally_uniform_highEnergy
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (a₁ B F : UnitAddCircle → ℝ)
    (ha₁ : ContDiff ℝ ∞ (fun z : ℝ => a₁ (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (ha₁pos : ∀ z, 0 < a₁ z) (hBpos : ∀ z, 0 < B z) (hFpos : ∀ z, 0 < F z)
    (slow : Cell → ℝ) (hSlow : SmoothPeriodicScalar (fun x => (slow x : ℂ)))
    (hLast : ∀ x : Cell, slow ![x 0,x 1,0] = slow x)
    (hMean : ∀ t : UnitAddCircle, (∫ u : UnitAddCircle, slow ![t,u,0]) = 0)
    (hαpos : ∀ x, 0 < layeredCoupledSlowProfile a₀ a₁ B slow x) :
    ∀ R > 0, ∃ T : ℝ, ∀ᶠ R' in 𝓝 R, 0 < R' →
      NoFlatOn (stationaryField (layeredCoupledSlowProfile a₀ a₁ B slow)
        (scaleTransverseTensor (layeredTransverseMatrix B 0 F) R') 0) (Ioi T) := by
  let α := layeredCoupledSlowProfile a₀ a₁ B slow
  let G := layeredTransverseMatrix B 0 F
  have hα : SmoothPeriodicScalar (fun x => (α x : ℂ)) :=
    layeredCoupledSlowProfile_smooth a₀ ha₀ hper a₁ B ha₁ hBs slow hSlow
  have hfixed (R : ℝ) (hR : 0 < R) :
      ∃ ε > 0, ∃ T : ℝ, ∀ r : Cell → ℝ,
        SmoothPeriodicScalar (fun x => (r x : ℂ)) → AxialDerivativesBounded 4 ε r →
        NoFlatOn (closedSlopeField ((fun x => R⁻¹*α x)+r) G 0 0) (Ioi T) := by
    let v (z : UnitAddCircle) := R⁻¹*a₁ z
    let w (x : Cell) := R⁻¹*slow x
    have hv : ContDiff ℝ ∞ (fun z : ℝ => v (z : UnitAddCircle)) := contDiff_const.mul ha₁
    have hvpos (z : UnitAddCircle) : 0 < v z := mul_pos (inv_pos.mpr hR) (ha₁pos z)
    have hw : SmoothPeriodicScalar (fun x => (w x : ℂ)) := by
      simp only [w,Complex.ofReal_mul]
      exact contDiff_const.mul hSlow
    have hwLast (x : Cell) : w ![x 0,x 1,0] = w x := congrArg (fun t : ℝ => R⁻¹*t) (hLast x)
    have hwMean (t : UnitAddCircle) : (∫ u : UnitAddCircle, w ![t,u,0]) = 0 := by
      simp only [w,integral_const_mul,hMean,mul_zero]
    have hProfile (x : Cell) : layeredCoupledSlowProfile a₀ v B w x = R⁻¹*α x := by
      simp only [layeredCoupledSlowProfile,α,v,w]
      ring
    have hProfilePos (x : Cell) : 0 < layeredCoupledSlowProfile a₀ v B w x := by
      rw [hProfile]
      exact mul_pos (inv_pos.mpr hR) (hαpos x)
    obtain ⟨ε,hε,T,hHigh⟩ := exists_layeredCoupledSlow_finite_flat_energies_nearby
      a₀ ha₀ hper hpos v B F hv hBs hFs hvpos hBpos hFpos w hw hwLast hwMean hProfilePos
    refine ⟨ε,hε,T,fun r hrs hrB E hE => ?_⟩
    have hTail := (hHigh r hrs hrB).1 E (show T ≤ E from hE.le)
    have hAxial : (fun x => layeredCoupledSlowProfile a₀ v B w x+r x) = (fun x => R⁻¹*α x)+r := by
      funext x
      change layeredCoupledSlowProfile a₀ v B w x+r x = R⁻¹*α x+r x
      rw [hProfile]
    have hOmit : ∃ k, ¬Present (stationaryField ((fun x => R⁻¹*α x)+r) G 0) k E :=
      (congrArg (fun f : Cell → ℝ => ∃ k, ¬Present (stationaryField f G 0) k E) hAxial).mp hTail
    exact (congrArg (fun A : Field => ∃ k, ¬Present A k E)
      (closedSlopeField_zeroSlope_zeroShear ((fun x => R⁻¹*α x)+r) G)).mpr hOmit
  simpa only [closedSlopeField_zeroSlope_zeroShear] using
    transverseScale_locally_uniform_highEnergy_of_fixedTransverse α hα G 0 0 hfixed

/-- Only finitely many transverse strengths on a compact positive
interval can have a flat energy for the prescribed slow profile. -/
theorem layeredCoupledSlow_transverseScale_flatParameters_finite
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (a₁ B F : UnitAddCircle → ℝ)
    (ha₁ : ContDiff ℝ ∞ (fun z : ℝ => a₁ (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (ha₁pos : ∀ z, 0 < a₁ z) (hBpos : ∀ z, 0 < B z) (hFpos : ∀ z, 0 < F z)
    (slow : Cell → ℝ) (hSlow : SmoothPeriodicScalar (fun x => (slow x : ℂ)))
    (hLast : ∀ x : Cell, slow ![x 0,x 1,0] = slow x)
    (hMean : ∀ t : UnitAddCircle, (∫ u : UnitAddCircle, slow ![t,u,0]) = 0)
    (hαpos : ∀ x, 0 < layeredCoupledSlowProfile a₀ a₁ B slow x)
    (l u : ℝ) (hl : 0 < l) (hlu : l ≤ u) :
    {R ∈ Icc l u | ∃ E, Flat (stationaryField (layeredCoupledSlowProfile a₀ a₁ B slow)
      (scaleTransverseTensor (layeredTransverseMatrix B 0 F) R) 0) E}.Finite := by
  let α := layeredCoupledSlowProfile a₀ a₁ B slow
  let G := layeredTransverseMatrix B 0 F
  have hα : SmoothPeriodicScalar (fun x => (α x : ℂ)) :=
    layeredCoupledSlowProfile_smooth a₀ ha₀ hper a₁ B ha₁ hBs slow hSlow
  have hG := layeredTransverseMatrix_continuous B 0 F (continuous_of_smooth_circle hBs)
    continuous_const (continuous_of_smooth_circle hFs)
  have hGsym := layeredTransverseMatrix_symmetric B 0 F
  have hJ : ContDiff ℝ ∞ (fun z : ℝ => ((0 : UnitAddCircle → ℝ) (z : UnitAddCircle))) := contDiff_const
  have hApos (z : UnitAddCircle) : 0 < layeredPerpendicularConductivity B 0 F z := by
    simpa [layeredPerpendicularConductivity] using hBpos z
  have hGpos := layeredTransverseMatrix_positive B 0 F hFpos hApos
  have hthin := (layeredTransverseMatrix_uniformThinBand_and_centralGap B 0 F hBs hJ hFs hFpos hApos).1
  have hlocal := layeredCoupledSlow_transverseScale_locally_uniform_highEnergy a₀ ha₀ hper hpos
    a₁ B F ha₁ hBs hFs ha₁pos hBpos hFpos slow hSlow hLast hMean hαpos
  have hTrans : TransverseFunction (0 : Cell → ℝ) := fun _ _ _ => rfl
  have hψ : ContDiff ℝ ∞ ((0 : Cell → ℝ) ∘ torusProjection) := contDiff_const
  simpa only [closedSlopeField_zeroSlope_zeroShear] using
    transverseScale_flatParameters_finite_of_locally_uniform_highEnergy α hα hαpos G
      hG hGsym hGpos hthin 0 hTrans hψ (by simpa only [closedSlopeField_zeroSlope_zeroShear] using hlocal)
      l u hl hlu

end PeriodicAcoustic.Class42
