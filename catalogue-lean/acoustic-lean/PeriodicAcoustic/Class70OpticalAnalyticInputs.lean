import PeriodicAcoustic.Class70OpticalDensityAnalytic
import PeriodicAcoustic.Class70IndependentOpticalPerturbedGauge
import PeriodicAcoustic.Class22FastGauge

/-! The normalized fast layered reference has the correct analytic
extension. An analytic transported perturbation is smooth on the real
torus, as required by the weak-fiber correspondence. -/

noncomputable section

open UnitAddTorus Set
open scoped ContDiff Matrix

namespace PeriodicAcoustic.Class70

def complexIndependentOpticalReference (B : Fin 2 → ℂ → ℂ)
    (u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ) (z : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (fun i : Fin 3 => Fin.cases 1
    (fun j => B j ((N : ℂ)*z 0)/(independentOpticalLength u j : ℂ)^2) i)

theorem analyticOnNhd_complexIndependentOpticalReference
    (B : Fin 2 → ℂ → ℂ) (u : Fin 2 → UnitAddCircle → ℝ) {N : ℕ} (hN : 0 < N)
    (a : ℝ) (w : Fin 3 → ℝ) (hWidth : w 0 ≤ a/(N : ℝ))
    (hB : ∀ j, AnalyticOnNhd ℂ (B j) (opticalStrip a)) (i j : Fin 3) :
    AnalyticOnNhd ℂ (fun z => complexIndependentOpticalReference B u N z i j) (coordinateStrip w) := by
  intro z hz
  unfold complexIndependentOpticalReference
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact analyticAt_const
    · have hCoord : AnalyticAt ℂ (fun q : Fin 3 → ℂ => q 0) z :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (0 : Fin 3)).analyticAt z
      have hScaled : (N : ℂ)*z 0 ∈ opticalStrip a :=
        abs_lt.mp (Class22.natScale_im_abs_lt_of_im_abs_lt_div hN ((hz 0).trans_le hWidth))
      have hScale : AnalyticAt ℂ (fun q : Fin 3 → ℂ => (N : ℂ)*q 0) z :=
        analyticAt_const.mul hCoord
      have h : AnalyticAt ℂ (fun q : Fin 3 → ℂ => B j ((N : ℂ)*q 0)) z :=
        (hB j _ hScaled).comp (f := fun q : Fin 3 → ℂ => (N : ℂ)*q 0) (x := z) hScale
      have hDen : AnalyticAt ℂ (fun _ : Fin 3 → ℂ => ((independentOpticalLength u j : ℂ)^2)⁻¹) z :=
        analyticAt_const
      simpa only [Fin.cases_succ,div_eq_mul_inv,Pi.mul_apply] using! h.mul hDen
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact analyticAt_const

theorem complexIndependentOpticalReference_agrees_real
    (B : Fin 2 → ℂ → ℂ) (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ)
    (hB : ∀ j (t : ℝ), B j t = (b j t : ℂ)) (x : Phase) (i j : Fin 3) :
    complexIndependentOpticalReference B u N (complexPhasePoint x) i j =
      (independentOpticalReference b u N (torusProjection x) i j : ℂ) := by
  unfold complexIndependentOpticalReference independentOpticalReference
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Complex.ofReal_one.symm
    · have hx : (N : ℂ)*(complexPhasePoint x) 0 = (((N : ℝ)*x 0 : ℝ) : ℂ) := by
        simp only [complexPhasePoint,Complex.ofReal_mul,Complex.ofReal_natCast]
      have hx' : (((N : ℝ)*x 0 : ℝ) : UnitAddCircle) = N • torusProjection x 0 := by
        change (((N : ℝ)*x 0 : ℝ) : UnitAddCircle) = N • (x 0 : UnitAddCircle)
        rw [← nsmul_eq_mul,AddCircle.coe_nsmul]
      simp only [Fin.cases_succ,hx,hB,hx',Complex.ofReal_div,Complex.ofReal_pow]
  · simp only [Matrix.diagonal_apply_ne _ hij,Complex.ofReal_zero]

private theorem smoothPeriodicScalar_of_analytic_extension
    (F : (Fin 3 → ℂ) → ℂ) (g : Cell → ℂ) (w : Fin 3 → ℝ)
    (hw : ∀ k, 0 < w k) (hF : AnalyticOnNhd ℂ F (coordinateStrip w))
    (hReal : ∀ t : Phase, F (complexPhasePoint t) = g (torusProjection t)) :
    SmoothPeriodicScalar g := by
  have hLift : ContDiff ℝ ∞ (complexPhasePoint : Phase → Fin 3 → ℂ) :=
    contDiff_pi.mpr fun i => Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
  have he : F ∘ complexPhasePoint = g ∘ torusProjection := funext hReal
  unfold SmoothPeriodicScalar
  rw [← he,contDiff_iff_contDiffAt]
  intro t
  have ht : complexPhasePoint t ∈ coordinateStrip w := by
    intro j
    simpa only [complexPhasePoint,Complex.ofReal_im,abs_zero] using hw j
  have hFa : AnalyticAt ℝ F (complexPhasePoint t) := (hF _ ht).restrictScalars
  exact hFa.contDiffAt.comp t hLift.contDiffAt

theorem normalizedAngularPrincipalError_smooth_of_analytic
    {J : Fin 2 → ℝ → ℝ} {C : ∀ j, AxialOpticalChart (J j)}
    (D : AngularOpticalDisplacement C) {A : Fin 2 → ℂ → ℂ} {a b : Fin 2 → ℝ}
    (E : ∀ j, ComplexOpticalChart (C j) (A j) (a j) (b j))
    (hA : ∀ j, AnalyticOnNhd ℂ (A j) (opticalStrip (a j)))
    (hAR : ∀ j (t : ℝ), A j t = (J j t : ℂ))
    (α : (Fin 3 → ℂ) → ℂ) (αreal : Cell → ℝ) (r : ℝ) (hr : 0 < r)
    (hb : ∀ j : Fin 2, 0 < b j)
    (hα : AnalyticOnNhd ℂ α (coordinateStrip (angularStripWidths r a)))
    (hα₀ : ∀ z ∈ coordinateStrip (angularStripWidths r a), α z ≠ 0)
    (hαR : ∀ x : Phase, α (complexPhasePoint x) = (αreal (torusProjection x) : ℂ))
    (Rreal : Field) (R : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (hR : ∀ i j, AnalyticOnNhd ℂ (fun z => R z i j) (coordinateStrip (angularStripWidths r a)))
    (hRR : ∀ x : Phase, ∀ i j, R (complexPhasePoint x) i j = (Rreal (torusProjection x) i j : ℂ))
    (i j : Fin 3) :
    SmoothPeriodicScalar (fun x => (normalizedAngularPrincipalError D αreal Rreal x i j : ℂ)) := by
  apply smoothPeriodicScalar_of_analytic_extension
    (fun x => independentOpticalPrincipalError α R A (fun j => (E j).inverse) x i j)
    _ (angularStripWidths r b)
  · intro k
    exact Fin.cases hr hb k
  · exact analyticOnNhd_independentOpticalPrincipalError A _ r a b hA
      (fun j => (E j).inverse_analyticOnNhd) (fun j => (E j).inverse_into) α R hα hα₀ hR i j
  · exact fun t => independentOpticalPrincipalError_agrees_real D E hAR α R αreal Rreal hαR hRR t i j

end PeriodicAcoustic.Class70

