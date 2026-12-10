import PeriodicAcoustic.Class70AnalyticGaugeSymbol
import PeriodicAcoustic.VariableScalarConductivity

/-! The analytic gauge symbol restricts to the differentiated scalar
term in the physical torus weak form. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

def complexPhasePoint (x : Phase) : Fin 3 → ℂ := fun i => (x i : ℂ)

theorem holomorphicMomentum_eq_scalarMomentum_of_real_extension
    (F : (Fin 3 → ℂ) → ℂ) (f : Cell → ℂ)
    (hExtension : ∀ y : Phase, F (complexPhasePoint y) = f (torusProjection y))
    (y : Phase) (i : Fin 3) (hF : DifferentiableAt ℂ F (complexPhasePoint y)) :
    holomorphicMomentum i F (complexPhasePoint y) = scalarMomentum i f (torusProjection y) := by
  let e : Fin 3 → ℂ := Pi.single i 1
  have hLine : HasDerivAt (fun t : ℝ => complexPhasePoint y+t • e) e 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (complexPhasePoint y)
  have hFD : HasFDerivAt F ((fderiv ℂ F (complexPhasePoint y)).restrictScalars ℝ)
      (complexPhasePoint y+(0 : ℝ) • e) := by
    simpa only [zero_smul,add_zero] using hF.hasFDerivAt.restrictScalars ℝ
  have h := hFD.comp_hasDerivAt 0 hLine
  have hComp : (fun t : ℝ => F (complexPhasePoint y+t • e)) =
      fun t : ℝ => f (torusProjection y+coordinateShift i t) := by
    funext t
    have hPoint : complexPhasePoint y+t • e = complexPhasePoint (y+t • coordinateUnit i) := by
      funext j
      simp only [complexPhasePoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,
        Complex.ofReal_mul,e,coordinateUnit]
      by_cases hij : j = i <;> simp [hij,Complex.real_smul]
    rw [hPoint,hExtension,torusProjection_translate]
  change HasDerivAt (fun t : ℝ => F (complexPhasePoint y+t • e)) (fderiv ℂ F (complexPhasePoint y) e) 0 at h
  rw [hComp] at h
  exact congrArg (-Complex.I * ·) h.deriv.symm

theorem stretchedGaugeAnalyticSymbol_eq_physical_at_real
    (q : (Fin 3 → ℂ) → ℂ) (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (f : Cell → ℝ) (A : Field) (E : ℝ)
    (U : Set (Fin 3 → ℂ)) (hU : ∀ y : Phase, complexPhasePoint y ∈ U)
    (hq : AnalyticOnNhd ℂ q U) (hRe : ∀ x ∈ U, 0 < (q x).re)
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun x => B x i j) U)
    (hFreal : ∀ y : Phase, analyticHalfDensity q (complexPhasePoint y) = (f (torusProjection y) : ℂ))
    (hBreal : ∀ y : Phase, ∀ i j, B (complexPhasePoint y) i j = (A (torusProjection y) i j : ℂ))
    (y : Phase) :
    stretchedGaugeAnalyticSymbol q B E (complexPhasePoint y) =
      (-(E : ℂ))/(f (torusProjection y) : ℂ)^2 -
        (∑ i, scalarMomentum i (scalarPhysicalFlux A f i) (torusProjection y))/(f (torusProjection y) : ℂ) := by
  let F := analyticHalfDensity q
  let flux (i : Fin 3) (x : Fin 3 → ℂ) := ∑ j, B x i j*holomorphicMomentum j F x
  have hF := (analyticHalfDensity_analytic_nonzero q U hq hRe).1
  have hFlux (i : Fin 3) : AnalyticOnNhd ℂ (flux i) U := by
    intro x hx
    exact Finset.analyticAt_fun_sum _ fun j _ => (hB i j x hx).mul
      (analyticOnNhd_holomorphicMomentum j F U hF x hx)
  have hFluxReal (i : Fin 3) (z : Phase) : flux i (complexPhasePoint z) =
      scalarPhysicalFlux A f i (torusProjection z) := by
    change (∑ j, B (complexPhasePoint z) i j*holomorphicMomentum j F (complexPhasePoint z)) =
      ∑ j, (A (torusProjection z) i j : ℂ)*scalarMomentum j (fun x => (f x : ℂ)) (torusProjection z)
    apply Finset.sum_congr rfl
    intro j _
    rw [hBreal z i j,holomorphicMomentum_eq_scalarMomentum_of_real_extension F
      (fun x => (f x : ℂ)) hFreal z j (hF _ (hU z)).differentiableAt]
  change (-(E : ℂ))/(F (complexPhasePoint y))^2 -
      (∑ i, holomorphicMomentum i (flux i) (complexPhasePoint y))/(F (complexPhasePoint y)) = _
  rw [show F (complexPhasePoint y) = (f (torusProjection y) : ℂ) from hFreal y]
  have hSum : (∑ i, holomorphicMomentum i (flux i) (complexPhasePoint y)) =
      ∑ i, scalarMomentum i (scalarPhysicalFlux A f i) (torusProjection y) :=
    Finset.sum_congr rfl fun i _ =>
      holomorphicMomentum_eq_scalarMomentum_of_real_extension (flux i) (scalarPhysicalFlux A f i)
        (hFluxReal i) y i ((hFlux i) _ (hU y)).differentiableAt
  rw [hSum]

end PeriodicAcoustic.Class70
