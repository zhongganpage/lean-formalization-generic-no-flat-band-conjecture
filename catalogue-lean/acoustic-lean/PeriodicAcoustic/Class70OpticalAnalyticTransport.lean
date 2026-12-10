import PeriodicAcoustic.Class70IndependentOpticalAnalytic
import PeriodicAcoustic.Class70AnalyticGaugeSymbol

/-! The fixed-width complex inverse optical charts carry analytic
coefficients, the inverse Jacobian, and small principal perturbations. -/

noncomputable section

open Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

def angularStripWidths (r : ℝ) (b : Fin 2 → ℝ) : Fin 3 → ℝ := Fin.cases r b

def complexAngularLift (G : Fin 2 → ℂ → ℂ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  Fin.cases (z 0) (fun j => G j (z j.succ))

theorem analyticOnNhd_complexAngularLift (G : Fin 2 → ℂ → ℂ) (r : ℝ) (b : Fin 2 → ℝ)
    (hG : ∀ j, AnalyticOnNhd ℂ (G j) (opticalStrip (b j))) :
    AnalyticOnNhd ℂ (complexAngularLift G) (coordinateStrip (angularStripWidths r b)) := by
  intro z hz
  apply analyticAt_pi_iff.mpr
  intro i
  have hCoord (j : Fin 3) : AnalyticAt ℂ (fun q : Fin 3 → ℂ => q j) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).analyticAt z
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hCoord 0
  · exact (hG j (z j.succ) (abs_lt.mp (hz j.succ))).comp
      (f := fun q : Fin 3 → ℂ => q j.succ) (x := z) (hCoord j.succ)

theorem mapsTo_complexAngularLift (G : Fin 2 → ℂ → ℂ) (r : ℝ) (a b : Fin 2 → ℝ)
    (hG : ∀ j, MapsTo (G j) (opticalStrip (b j)) (opticalStrip (a j))) :
    MapsTo (complexAngularLift G) (coordinateStrip (angularStripWidths r b))
      (coordinateStrip (angularStripWidths r a)) := by
  intro z hz i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hz 0
  · exact abs_lt.mpr (hG j (abs_lt.mp (hz j.succ)))

theorem complexAngularLift_add_int (G : Fin 2 → ℂ → ℂ) (r : ℝ) (b : Fin 2 → ℝ)
    (hG : ∀ j z, z ∈ opticalStrip (b j) → ∀ n : ℤ, G j (z+(n : ℂ)) = G j z+(n : ℂ))
    (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip (angularStripWidths r b)) (n : Fin 3 → ℤ) :
    complexAngularLift G (z+(fun i => (n i : ℂ))) =
      complexAngularLift G z+(fun i => (n i : ℂ)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact hG j (z j.succ) (abs_lt.mp (hz j.succ)) (n j.succ)

theorem ComplexOpticalChart.inverse_analyticOnNhd {J : ℝ → ℝ} {C : AxialOpticalChart J}
    {A : ℂ → ℂ} {a b : ℝ} (D : ComplexOpticalChart C A a b) :
    AnalyticOnNhd ℂ D.inverse (opticalStrip b) := by
  have h : DifferentiableOn ℂ D.inverse (opticalStrip b) := fun z hz =>
    (D.inverse_deriv z hz).differentiableAt.differentiableWithinAt
  exact h.analyticOnNhd (isOpen_opticalStrip b)

def complexAngularJacobianEntries (A G : Fin 2 → ℂ → ℂ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  Fin.cases 1 (fun j => A j (G j (z j.succ)))

theorem analyticOnNhd_complexAngularJacobianEntries (A G : Fin 2 → ℂ → ℂ)
    (r : ℝ) (a b : Fin 2 → ℝ)
    (hA : ∀ j, AnalyticOnNhd ℂ (A j) (opticalStrip (a j)))
    (hG : ∀ j, AnalyticOnNhd ℂ (G j) (opticalStrip (b j)))
    (hMaps : ∀ j, MapsTo (G j) (opticalStrip (b j)) (opticalStrip (a j))) (i : Fin 3) :
    AnalyticOnNhd ℂ (fun z => complexAngularJacobianEntries A G z i)
      (coordinateStrip (angularStripWidths r b)) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · intro z _
    exact analyticAt_const
  · intro z hz
    have hzj : z j.succ ∈ opticalStrip (b j) := abs_lt.mp (hz j.succ)
    have h : AnalyticAt ℂ (fun w : ℂ => A j (G j w)) (z j.succ) := (hA j _ (hMaps j hzj)).comp (hG j _ hzj)
    exact h.comp (f := fun q : Fin 3 → ℂ => q j.succ) (x := z) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ)
      j.succ).analyticAt z)

def independentOpticalPrincipalError
    (α : (Fin 3 → ℂ) → ℂ) (R : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (A G : Fin 2 → ℂ → ℂ) (z : Fin 3 → ℂ) (i j : Fin 3) : ℂ :=
  complexAngularJacobianEntries A G z i * R (complexAngularLift G z) i j *
    complexAngularJacobianEntries A G z j / α (complexAngularLift G z)

theorem norm_independentOpticalPrincipalError_entry_le
    (α : (Fin 3 → ℂ) → ℂ) (R : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (A G : Fin 2 → ℂ → ℂ) (z : Fin 3 → ℂ) (i j : Fin 3) (K ε m : ℝ)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hm : 0 < m) (hα : m ≤ (α (complexAngularLift G z)).re)
    (hJ : ∀ k, ‖complexAngularJacobianEntries A G z k‖ ≤ K)
    (hR : ‖R (complexAngularLift G z) i j‖ ≤ ε) :
    ‖independentOpticalPrincipalError α R A G z i j‖ ≤ (K^2/m)*ε := by
  have hD := hα.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  unfold independentOpticalPrincipalError
  rw [norm_div,norm_mul,norm_mul]
  have hNum := mul_le_mul
    (mul_le_mul (hJ i) hR (norm_nonneg _) hK) (hJ j) (norm_nonneg _) (mul_nonneg hK hε)
  calc
    _ ≤ K*ε*K / ‖α (complexAngularLift G z)‖ :=
      div_le_div_of_nonneg_right hNum (norm_nonneg _)
    _ ≤ K*ε*K/m := div_le_div_of_nonneg_left (by positivity) hm hD
    _ = _ := by ring

def independentOpticalAnalyticSymbol (q α : (Fin 3 → ℂ) → ℂ)
    (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ) (E : ℝ) (z : Fin 3 → ℂ) : ℂ :=
  stretchedGaugeAnalyticSymbol q B 0 z - (E : ℂ)/α z

theorem analyticOnNhd_independentOpticalAnalyticSymbol
    (q α : (Fin 3 → ℂ) → ℂ) (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ) (E : ℝ)
    (U : Set (Fin 3 → ℂ)) (hq : AnalyticOnNhd ℂ q U) (hRe : ∀ z ∈ U, 0 < (q z).re)
    (hα : AnalyticOnNhd ℂ α U) (hα₀ : ∀ z ∈ U, α z ≠ 0)
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun z => B z i j) U) :
    AnalyticOnNhd ℂ (independentOpticalAnalyticSymbol q α B E) U := by
  intro z hz
  exact (analyticOnNhd_stretchedGaugeAnalyticSymbol q B 0 U hq hRe hB z hz).sub
    (analyticAt_const.div (hα z hz) (hα₀ z hz))

end PeriodicAcoustic.Class70

