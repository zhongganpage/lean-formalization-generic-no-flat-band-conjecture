import PeriodicAcoustic.Class70OpticalPrincipalReal
import PeriodicAcoustic.Class70OpticalAnalyticGaugeReal

/-! The physical inverse Jacobian and half-density have the same
analytic extensions as their explicit two-circle formulas. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class70

def complexAngularInverseJacobian (A G : Fin 2 → ℂ → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  ∏ j : Fin 2, (A j (G j (z j.succ)))⁻¹

theorem analyticOnNhd_complexAngularInverseJacobian (A G : Fin 2 → ℂ → ℂ)
    (r : ℝ) (a b : Fin 2 → ℝ)
    (hA : ∀ j, AnalyticOnNhd ℂ (A j) (opticalStrip (a j)))
    (hA₀ : ∀ j z, z ∈ opticalStrip (a j) → A j z ≠ 0)
    (hG : ∀ j, AnalyticOnNhd ℂ (G j) (opticalStrip (b j)))
    (hMaps : ∀ j, MapsTo (G j) (opticalStrip (b j)) (opticalStrip (a j))) :
    AnalyticOnNhd ℂ (complexAngularInverseJacobian A G) (coordinateStrip (angularStripWidths r b)) := by
  intro z hz
  apply Finset.analyticAt_fun_prod
  intro j _
  have h := analyticOnNhd_complexAngularJacobianEntries A G r a b hA hG hMaps j.succ z hz
  have he : A j (G j (z j.succ)) ≠ 0 := hA₀ j _ (hMaps j (abs_lt.mp (hz j.succ)))
  exact h.inv he

theorem complexAngularInverseJacobian_lattice_add (A G : Fin 2 → ℂ → ℂ)
    (r : ℝ) (a b : Fin 2 → ℝ)
    (hMaps : ∀ j, MapsTo (G j) (opticalStrip (b j)) (opticalStrip (a j)))
    (hAP : ∀ j z, z ∈ opticalStrip (a j) → ∀ n : ℤ, A j (z+(n : ℂ)) = A j z)
    (hGP : ∀ j z, z ∈ opticalStrip (b j) → ∀ n : ℤ, G j (z+(n : ℂ)) = G j z+(n : ℂ))
    (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip (angularStripWidths r b)) (n : Fin 3 → ℤ) :
    complexAngularInverseJacobian A G (z+(fun j => (n j : ℂ))) =
      complexAngularInverseJacobian A G z := by
  apply Finset.prod_congr rfl
  intro j _
  have hzj : z j.succ ∈ opticalStrip (b j) := abs_lt.mp (hz j.succ)
  change (A j (G j (z j.succ+(n j.succ : ℂ))))⁻¹ = _
  rw [hGP j _ hzj,hAP j _ (hMaps j hzj)]

theorem complexAngularInverseJacobian_agrees_real
    {J : Fin 2 → ℝ → ℝ} {C : ∀ j, AxialOpticalChart (J j)}
    (D : AngularOpticalDisplacement C) {A : Fin 2 → ℂ → ℂ} {a b : Fin 2 → ℝ}
    (E : ∀ j, ComplexOpticalChart (C j) (A j) (a j) (b j))
    (hA : ∀ j (t : ℝ), A j t = (J j t : ℂ)) (hJ : ∀ j t, 0 < J j t) (x : Phase) :
    complexAngularInverseJacobian A (fun j => (E j).inverse) (complexPhasePoint x) =
      (displacementJacobian D.inverse (torusProjection x) : ℂ) := by
  let u (j : Fin 2) := (J j ((C j).map.symm (x j.succ)))⁻¹
  have hρ : displacementJacobian D.inverse (torusProjection x) = u 0*u 1 := by
    rw [displacementJacobian,D.inverse_matrix_lift,Matrix.det_diagonal,Fin.prod_univ_succ,
      Fin.prod_univ_two]
    change |1*(u 0*u 1)| = u 0*u 1
    rw [one_mul,abs_of_pos (mul_pos (inv_pos.mpr (hJ 0 _)) (inv_pos.mpr (hJ 1 _)))]
  rw [hρ]
  calc
    _ = ∏ j : Fin 2, (u j : ℂ) := by
      apply Finset.prod_congr rfl
      intro j _
      change (A j ((E j).inverse (x j.succ : ℂ)))⁻¹ = (u j : ℂ)
      rw [(E j).inverse_real,hA,Complex.ofReal_inv]
    _ = _ := by rw [Fin.prod_univ_two,Complex.ofReal_mul]

def complexIndependentOpticalDensity (A G : Fin 2 → ℂ → ℂ)
    (α : (Fin 3 → ℂ) → ℂ) (z : Fin 3 → ℂ) : ℂ :=
  α (complexAngularLift G z)*complexAngularInverseJacobian A G z

theorem complexIndependentOpticalDensity_agrees_real
    {J : Fin 2 → ℝ → ℝ} {C : ∀ j, AxialOpticalChart (J j)}
    (D : AngularOpticalDisplacement C) {A : Fin 2 → ℂ → ℂ} {a b : Fin 2 → ℝ}
    (E : ∀ j, ComplexOpticalChart (C j) (A j) (a j) (b j))
    (hA : ∀ j (t : ℝ), A j t = (J j t : ℂ)) (hJ : ∀ j t, 0 < J j t)
    (α : (Fin 3 → ℂ) → ℂ) (αreal : Cell → ℝ)
    (hα : ∀ x : Phase, α (complexPhasePoint x) = (αreal (torusProjection x) : ℂ)) (x : Phase) :
    complexIndependentOpticalDensity A (fun j => (E j).inverse) α (complexPhasePoint x) =
      (((αreal (displacementMap D.inverse (torusProjection x)) *
        displacementJacobian D.inverse (torusProjection x)) : ℝ) : ℂ) := by
  rw [complexIndependentOpticalDensity, complexAngularLift_agrees_real D E x,hα,
    displacementLift_descends, complexAngularInverseJacobian_agrees_real D E hA hJ x, Complex.ofReal_mul]

theorem independentOpticalHalfDensity_agrees_complex
    {J : Fin 2 → ℝ → ℝ} {C : ∀ j, AxialOpticalChart (J j)}
    (D : AngularOpticalDisplacement C) {A : Fin 2 → ℂ → ℂ} {a b : Fin 2 → ℝ}
    (E : ∀ j, ComplexOpticalChart (C j) (A j) (a j) (b j))
    (hA : ∀ j (t : ℝ), A j t = (J j t : ℂ)) (hJ : ∀ j t, 0 < J j t)
    (α : (Fin 3 → ℂ) → ℂ) (αreal : Cell → ℝ) (hPos : ∀ x, 0 < αreal x)
    (hα : ∀ x : Phase, α (complexPhasePoint x) = (αreal (torusProjection x) : ℂ)) (x : Phase) :
    analyticHalfDensity (complexIndependentOpticalDensity A (fun j => (E j).inverse) α)
      (complexPhasePoint x) = (independentOpticalHalfDensity D αreal (torusProjection x) : ℂ) := by
  let q := αreal (displacementMap D.inverse (torusProjection x)) *
    displacementJacobian D.inverse (torusProjection x)
  have hq : 0 ≤ q := (mul_pos (hPos _) (displacementJacobian_pos_of_inverse D.smooth_inverse
    D.smooth_forward D.right _)).le
  rw [analyticHalfDensity, complexIndependentOpticalDensity_agrees_real D E hA hJ α αreal hα x]
  change ((q : ℂ) ^ (1/2 : ℂ)) = (Real.sqrt q : ℂ)
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hq,Complex.ofReal_div]
  simp only [Complex.ofReal_one,Complex.ofReal_ofNat]

end PeriodicAcoustic.Class70

