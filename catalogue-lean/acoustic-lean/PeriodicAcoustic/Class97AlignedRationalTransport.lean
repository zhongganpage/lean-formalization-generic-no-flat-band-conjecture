import PeriodicAcoustic.Class97RationalTransport
import PeriodicAcoustic.MarkedAxisAlignment

/-! Exclusion in the original Bloch marking after rational torus transport. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class97

open Class31

/-- Transport any reference exclusion stable under smooth positive
scalar multiplication and a supported bounded target potential. -/
theorem rational_coordinateClearing_omitted_of_reference
    (χ ψ : Fin 3 → Cell → ℝ) (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ))
    (hΦ : ∀ i, RationalFourier (mappedCoordinateCharacter (displacementMap χ) i))
    (B : Field) (hB : ∀ i j, FiniteRealFourier (fun x => B x i j))
    (hReference : ∀ (f : Cell → ℝ), ContDiff ℝ ∞ (f ∘ torusProjection) → (∀ x, 0 < f x) →
      ∀ (W : CellL2 →L[ℂ] CellL2) (E : ℝ) (U : Set Phase), IsOpen U → U.Nonempty →
        ∃ k ∈ U, ¬ PresentWithPotential (fun x i j => B x i j * f x^2) W k E) :
    ∃ Q : Cell → ℂ, FiniteComplexFourier Q ∧ (∀ x, Q x ≠ 0) ∧
      ∀ p : Cell → ℝ, FiniteRealFourier p → (∀ x, 0 < p x) →
        let A := inverseJacobianScaled χ B (fun x => p x * Complex.normSq (Q x))
        (∀ i j, FiniteRealFourier (fun x => A x i j)) ∧
        ∀ E : ℝ, ∀ U : Set Phase, IsOpen U → U.Nonempty → ∃ k ∈ U, ¬ Present A k E := by
  obtain ⟨Q, hQ, hQ0, hscope⟩ := rational_coordinateClearing_present_iff χ ψ hχ hψ hl hr hΦ B hB
  refine ⟨Q, hQ, hQ0, fun p hp hpos => ?_⟩
  obtain ⟨hs, hFinite, hρ, hPresent⟩ := hscope p hp hpos
  let s (x : Cell) := p x * Complex.normSq (Q x)
  have hsmooth : ContDiff ℝ ∞ (s ∘ torusProjection) := by
    have hC := (FiniteComplexFourier.ofReal hp).smooth
    have hR : ContDiff ℝ ∞ (p ∘ torusProjection) :=
      Complex.reCLM.contDiff.comp hC
    have hQ' : ContDiff ℝ ∞ (fun y : Phase => Complex.normSq (Q (torusProjection y))) := by
      have hRe := Complex.reCLM.contDiff.comp hQ.smooth
      have hIm := Complex.imCLM.contDiff.comp hQ.smooth
      simpa only [Complex.normSq_apply, Function.comp_apply, Complex.reCLM_apply,
        Complex.imCLM_apply] using (hRe.mul hRe).add (hIm.mul hIm)
    exact hR.mul hQ'
  let f (y : Cell) := Real.sqrt (s (displacementMap ψ y) /
    displacementJacobian χ (displacementMap ψ y))
  have hspos (y : Cell) :
      0 < s (displacementMap ψ y) / displacementJacobian χ (displacementMap ψ y) :=
    div_pos (hs _) (displacementJacobian_pos_of_inverse hχ hψ hl _)
  have hfs : ContDiff ℝ ∞ (f ∘ torusProjection) := by
    have hp' := hsmooth.comp hψ.lift
    have hJ := (hχ.jacobian_smooth_of_inverse hψ hl).comp hψ.lift
    change ContDiff ℝ ∞ (fun y => s (torusProjection (displacementLift ψ y))) at hp'
    change ContDiff ℝ ∞ (fun y => displacementJacobian χ (torusProjection (displacementLift ψ y))) at hJ
    simp only [displacementLift_descends] at hp' hJ
    exact (hp'.div hJ (fun y => (displacementJacobian_pos_of_inverse hχ hψ hl _).ne')).sqrt
      (fun y => (hspos (torusProjection y)).ne')
  have hfpos (y : Cell) := Real.sqrt_pos.mpr (hspos y)
  have hEq : inverseJacobianTransported χ ψ B s = fun y i j => B y i j * f y ^ 2 := by
    funext y i j
    simp only [inverseJacobianTransported, f, Real.sq_sqrt (hspos y).le]
    ring
  refine ⟨hFinite, fun E U hU hne => ?_⟩
  obtain ⟨k, hk, hnot⟩ := hReference f hfs hfpos
    (-(E : ℂ) • potentialOperator (displacementJacobian ψ) hρ) 0 U hU hne
  refine ⟨k, hk, fun hpresent => hnot ?_⟩
  rw [← hEq]
  exact (hPresent E k).mp hpresent

/-- The marked axial alignment gives the required reference exclusion. -/
theorem rational_coordinateClearing_omitted_in_open
    (χ ψ : Fin 3 → Cell → ℝ) (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ))
    (hΦ : ∀ i, RationalFourier (mappedCoordinateCharacter (displacementMap χ) i))
    (B : Field) (hB : ∀ i j, FiniteRealFourier (fun x => B x i j))
    (hsym : ∀ x i j, B x i j = B x j i) (hinv : AxiallyInvariant B)
    (e : Phase) (θ : Cell → ℝ) (hθ : ∀ x, 0 < θ x)
    (halign : ∀ x i, (∑ j, B x i j * e j) = if i = 0 then θ x else 0)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic B a) :
    ∃ Q : Cell → ℂ, FiniteComplexFourier Q ∧ (∀ x, Q x ≠ 0) ∧
      ∀ p : Cell → ℝ, FiniteRealFourier p → (∀ x, 0 < p x) →
        let A := inverseJacobianScaled χ B (fun x => p x * Complex.normSq (Q x))
        (∀ i j, FiniteRealFourier (fun x => A x i j)) ∧
        ∀ E : ℝ, ∀ U : Set Phase, IsOpen U → U.Nonempty → ∃ k ∈ U, ¬ Present A k E := by
  apply rational_coordinateClearing_omitted_of_reference χ ψ hχ hψ hl hr hΦ B hB
  intro f hf hpos W E U hU hne
  exact markedAxisAlignment_scalarSmooth_omitted_in_open
    B (fun i j => (FiniteComplexFourier.ofReal (hB i j)).smooth)
    hsym hinv e θ hθ halign ha hell f hf hpos W E U hU hne

end PeriodicAcoustic.Class97
