import PeriodicAcoustic.Class70OpticalDensityAnalytic

/-! The half-density has a common zero-free strip fixed before choosing
the axial winding. -/

noncomputable section

open UnitAddTorus Set

namespace PeriodicAcoustic.Class70

theorem exists_commonPositiveOpticalDensityStrip
    {J : Fin 2 → ℝ → ℝ} {C : ∀ j, AxialOpticalChart (J j)}
    (D : AngularOpticalDisplacement C)
    {A : Fin 2 → ℂ → ℂ} {a b : Fin 2 → ℝ}
    (E : ∀ j, ComplexOpticalChart (C j) (A j) (a j) (b j))
    (hA : ∀ j, AnalyticOnNhd ℂ (A j) (opticalStrip (a j)))
    (hA₀ : ∀ j z, z ∈ opticalStrip (a j) → A j z ≠ 0)
    (hAP : ∀ j z, z ∈ opticalStrip (a j) → ∀ n : ℤ, A j (z+(n : ℂ)) = A j z)
    (hAR : ∀ j (t : ℝ), A j t = (J j t : ℂ)) (hJ : ∀ j (t : ℝ), 0 < J j t)
    (α : (Fin 3 → ℂ) → ℂ) (αreal : Cell → ℝ) (hPos : ∀ x, 0 < αreal x)
    (r : ℝ) (hr : 0 < r) (hb : ∀ j, 0 < b j)
    (hα : AnalyticOnNhd ℂ α (coordinateStrip (angularStripWidths r a)))
    (hαP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip (angularStripWidths r a) →
      α (z+(fun j => (n j : ℂ))) = α z)
    (hαR : ∀ x : Phase, α (complexPhasePoint x) = (αreal (torusProjection x) : ℂ)) :
    let q := complexIndependentOpticalDensity A (fun j => (E j).inverse) α
    let w := angularStripWidths r b
    ∃ s > 0, ∃ m > 0,
      coordinateStrip (fun _ => s) ⊆ coordinateStrip w ∧
      AnalyticOnNhd ℂ q (coordinateStrip (fun _ => s)) ∧
      (∀ z ∈ coordinateStrip (fun _ => s), m ≤ (q z).re) ∧
      (∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip (fun _ => s) →
        q (z+(fun j => (n j : ℂ))) = q z) := by
  intro q w
  let G (j : Fin 2) := (E j).inverse
  have hG (j : Fin 2) := (E j).inverse_analyticOnNhd
  have hGP (j : Fin 2) := (E j).inverse_add_int
  have hMaps (j : Fin 2) := (E j).inverse_into
  have hw (j : Fin 3) : 0 < w j := Fin.cases hr hb j
  have hC := mapsTo_complexAngularLift G r a b hMaps
  have hq : AnalyticOnNhd ℂ q (coordinateStrip w) := by
    intro z hz
    have hComp : AnalyticAt ℂ (fun y => α (complexAngularLift G y)) z :=
      (hα _ (hC hz)).comp (analyticOnNhd_complexAngularLift G r b hG z hz)
    exact hComp.mul (analyticOnNhd_complexAngularInverseJacobian A G r a b hA hA₀ hG hMaps z hz)
  have hqP (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip w) :
      q (z+(fun j => (n j : ℂ))) = q z := by
    change complexIndependentOpticalDensity A G α _ = complexIndependentOpticalDensity A G α _
    simp only [complexIndependentOpticalDensity,complexAngularLift_add_int G r b hGP z hz n,
      complexAngularInverseJacobian_lattice_add A G r a b hMaps hAP hGP z hz n,hαP _ n (hC hz)]
  have hqR (x : Phase) : 0 < (q (complexPhasePoint x)).re := by
    change 0 < (complexIndependentOpticalDensity A G α (complexPhasePoint x)).re
    rw [complexIndependentOpticalDensity_agrees_real D E hAR hJ α αreal hαR x,Complex.ofReal_re]
    exact mul_pos (hPos _) (displacementJacobian_pos_of_inverse D.smooth_inverse D.smooth_forward D.right _)
  obtain ⟨s,hs,m,hm,hSub,hBound⟩ := exists_positive_real_part_coordinateStrip
    w hw q hq hqP hqR
  exact ⟨s,hs,m,hm,hSub,hq.mono hSub,hBound,fun z n hz => hqP z n (hSub hz)⟩

end PeriodicAcoustic.Class70

