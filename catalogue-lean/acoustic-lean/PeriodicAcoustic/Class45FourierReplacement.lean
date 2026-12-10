import PeriodicAcoustic.Class45AllEnergyNoFlat
import PeriodicAcoustic.Class45SampledLayer
import PeriodicAcoustic.FiniteRealFourierAxialApproximation

/-! Finite Fourier replacements of a sheared source coefficient in the
axial tolerance allowed by the all-energy omission theorem. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class45

open Class31 Class35 Class37 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The original sampled profile without the optional error is smooth
under the marked transverse coordinate change. -/
theorem originalCompensatedAxialProfile_smooth
    (η : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hLast : ∀ x, displacementMap (transverseProductDisplacement η) x 2 = x 2)
    (a₀ : UnitAddCircle → ℝ) (ha₀ : ContDiff ℝ ∞ (fun t : ℝ => a₀ (t : UnitAddCircle)))
    (a₁ : TransverseCell → ℝ) (ha₁ : ContDiff ℝ ∞ (a₁ ∘ transverseTorusProjection))
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (N M : ℕ) (k : ℤ) :
    SmoothPeriodicScalar (fun x => (originalCompensatedAxialProfile η a₀ a₁ β N M k 0 x : ℂ)) := by
  let A (t : ℝ) := a₀ (t : UnitAddCircle)
  have hper : Function.Periodic A 1 := by
    intro t
    simp only [A,AddCircle.coe_add,AddCircle.coe_period,add_zero]
  have hLift : hper.lift = a₀ := by
    funext t
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective t
    rfl
  have h₀ : SmoothPeriodicScalar (fun x => (axialProfile A x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth A hper ha₀)
  have hBase : SmoothPeriodicScalar (fun x => (tiltedCompensatedAxialProfile a₀ a₁ β N M k 0 x : ℂ)) := by
    rw [← hLift,tiltedCompensatedAxialProfile_eq_separated,add_zero]
    simp only [Pi.add_apply,Pi.mul_apply,Complex.ofReal_add,Complex.ofReal_mul]
    exact ((sampledLastLayer_smooth a₁ ha₁ M).mul h₀).add (compensatedWinding_smooth hβ N M k)
  have heq : transverseTransportedAxialProfile η (tiltedCompensatedAxialProfile a₀ a₁ β N M k 0) =
      originalCompensatedAxialProfile η a₀ a₁ β N M k 0 :=
    funext (tiltedCompensatedAxialProfile_pullback η hLast a₀ a₁ β N M k 0)
  simpa only [heq] using transverseTransportedAxialProfile_smooth η hη hBase

/-- Replacing the axial coefficient within the available tolerance
gives an all-energy finite Fourier tensor with the original transverse
block when the latter is trigonometric. -/
theorem exists_mixedLayered_noFlatOn_finiteFourier_replacement
    (D J F : UnitAddCircle → ℝ)
    (hD : FiniteRealFourier (fun x : Cell => D (x 2)))
    (hJ : FiniteRealFourier (fun x : Cell => J (x 2)))
    (hF : FiniteRealFourier (fun x : Cell => F (x 2)))
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (I : Set ℝ) {ε : ℝ} (hε : 0 < ε)
    (hOmit : ∀ q : Cell → ℝ, SmoothPeriodicScalar (fun x => (q x : ℂ)) →
      AxialDerivativesBounded 4 ε q →
      NoFlatOn (stationaryField (α+q) (layeredTransverseMatrix D J F) 0) I) :
    ∃ a : Cell → ℝ, SmoothPeriodicScalar (fun x => (a x : ℂ)) ∧
      AxialDerivativesBounded 4 ε (a-α) ∧
      let P := stationaryField a (layeredTransverseMatrix D J F) 0
      (∀ i j, FiniteRealFourier (fun x => P x i j)) ∧ NoFlatOn P I := by
  obtain ⟨a,ha,has,hB⟩ := exists_finiteRealFourier_axialApproximation α hα 4 hε
  have hs : SmoothPeriodicScalar (fun x => ((a-α) x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => ((a-α) (torusProjection x) : ℂ))
    simpa only [Pi.sub_apply,Complex.ofReal_sub,Function.comp_apply] using has.sub hα
  have h := hOmit (a-α) hs hB
  rw [← add_sub_assoc,add_sub_cancel_left] at h
  refine ⟨a,has,hB,?_,h⟩
  intro i j
  change FiniteRealFourier (fun x => paddedTransverseMatrix (a x)
    (layeredTransverseMatrix D J F (transversePoint x)) i j)
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [paddedTransverseMatrix_zero_zero] using ha
    · simpa only [paddedTransverseMatrix_zero_succ] using FiniteRealFourier.const 0
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [paddedTransverseMatrix_succ_zero] using FiniteRealFourier.const 0
    · simp only [paddedTransverseMatrix_succ_succ]
      fin_cases i <;> fin_cases j
      · exact hD
      · exact hJ
      · exact hJ
      · exact hF


set_option maxHeartbeats 1800000 in
/-- For each admissible pair of fast scales, the original tensor with
trigonometric transverse entries has positive finite Fourier
replacements as close as prescribed in the axial derivative norm. -/
theorem exists_originalCompensated_allEnergy_finiteFourier_replacement
    (D J F : UnitAddCircle → ℝ)
    (hD : ContDiff ℝ ∞ (fun z : ℝ => D (z : UnitAddCircle)))
    (hJ : ContDiff ℝ ∞ (fun z : ℝ => J (z : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hDFourier : FiniteRealFourier (fun x : Cell => D (x 2)))
    (hJFourier : FiniteRealFourier (fun x : Cell => J (x 2)))
    (hFFourier : FiniteRealFourier (fun x : Cell => F (x 2)))
    (hGpos : ∀ y (u : TransversePhase), u ≠ 0 →
      0 < ∑ i, ∑ j, layeredTransverseMatrix D J F y i j*(u i*u j))
    (a₀ : UnitAddCircle → ℝ) (ha₀ : ContDiff ℝ ∞ (fun t : ℝ => a₀ (t : UnitAddCircle)))
    (hpos : ∀ t, 0 < a₀ t)
    (a₁ : TransverseCell → ℝ) (ha₁ : ContDiff ℝ ∞ (a₁ ∘ transverseTorusProjection))
    (ha₁pos : ∀ y, 0 < a₁ y)
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ (x : Cell) (v : UnitAddCircle),
      (∫ u : UnitAddCircle, β (transverseFastPoint x ![u,v])) = 0)
    (winding : ℕ → ℤ) (hwinding : ∀ N,
      |(winding N : ℝ)+layeredMeanSlope J F*N| ≤ 1/2)
    {a : ℝ} (ha : 0 < a)
    (hFloor : ∀ᶠ j in twoFastScaleFilter,
      ∀ x, a ≤ tiltedCompensatedAxialProfile a₀ a₁ β j.1 j.2 (winding j.1) 0 x) :
    ∃ (η : Fin 2 → TransverseCell → ℝ) (ρ : ℝ), 0 < ρ ∧ ∃ N₀ : ℕ,
      ∀ N M : ℕ, N₀ ≤ N → (M : ℝ) ≤ ρ*N → ∀ {δ : ℝ}, 0 < δ →
      let α := originalCompensatedAxialProfile η a₀ a₁ β N M (winding N) 0
      ∃ p : Cell → ℝ, AxialDerivativesBounded 4 δ (p-α) ∧
        let P := stationaryField p (layeredTransverseMatrix D J F) 0
        (∀ i j, FiniteRealFourier (fun x => P x i j)) ∧
        (∃ γ > 0, RealElliptic P γ) ∧ NoFlatOn P univ := by
  obtain ⟨η,hη,hfix,ε,hε,ρ,hρ,N₀,hOmit⟩ := exists_originalCompensated_allEnergy_omission
    D J F hD hJ hF hGpos a₀ ha₀ hpos a₁ ha₁ ha₁pos β hβ hMean winding hwinding ha hFloor
  obtain ⟨σ,hσ,N₁,hR⟩ := (eventually_twoFastScaleFilter_iff _).mp hFloor
  refine ⟨η,min ρ σ,lt_min hρ hσ,max N₀ N₁,?_⟩
  intro N M hN hM δ hδ
  let α := originalCompensatedAxialProfile η a₀ a₁ β N M (winding N) 0
  let κ := min δ (min ε (a/2))
  have hκ : 0 < κ := lt_min hδ (lt_min hε (half_pos ha))
  have hκδ : κ ≤ δ := min_le_left _ _
  have hκε : κ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hκa : κ ≤ a/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hLast (x : Cell) := (hfix x).2
  have hFloor' (x : Cell) : a ≤ α x := by
    have heq : tiltedCompensatedAxialProfile a₀ a₁ β N M (winding N) 0
        (displacementMap (transverseProductDisplacement η) x) = α x :=
      tiltedCompensatedAxialProfile_pullback η hLast a₀ a₁ β N M (winding N) 0 x
    rw [← heq]
    exact hR N M ((le_max_right _ _).trans hN)
      (hM.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N))) _
  have hαs := originalCompensatedAxialProfile_smooth η hη hLast a₀ ha₀ a₁ ha₁ β hβ N M (winding N)
  obtain ⟨p,hps,hBudget,hFourier,hNoFlat⟩ :=
    exists_mixedLayered_noFlatOn_finiteFourier_replacement D J F hDFourier hJFourier hFFourier
      α hαs univ hκ (by
        intro q hq hb
        have heq : originalCompensatedAxialProfile η a₀ a₁ β N M (winding N) q = α+q := by
          funext x
          simp [α,originalCompensatedAxialProfile]
        rw [← heq]
        exact hOmit N M ((le_max_left _ _).trans hN)
          (hM.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N))) q hq
          (fun j hj x => (hb j hj x).trans hκε))
  refine ⟨p,fun j hj x => (hBudget j hj x).trans hκδ,hFourier,?_,hNoFlat⟩
  have hp₀ (x : Cell) : 0 < p x := by
    have hb := (abs_le.mp (hBudget 0 (by decide) x)).1
    change -κ ≤ p x-α x at hb
    linarith only [hFloor' x,hb,hκa,ha]
  exact (positiveField_iff_uniform (stationaryField_continuous p (layeredTransverseMatrix D J F) 0
    (Complex.continuous_re.comp hps.continuous)
    (layeredTransverseMatrix_continuous D J F (continuous_of_smooth_circle hD)
      (continuous_of_smooth_circle hJ) (continuous_of_smooth_circle hF)))).mp
    (stationaryField_positive p (layeredTransverseMatrix D J F) 0 hp₀ hGpos)

end PeriodicAcoustic.Class45

