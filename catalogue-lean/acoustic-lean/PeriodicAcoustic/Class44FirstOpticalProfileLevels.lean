import PeriodicAcoustic.Class39OpticalDerivativeBounds
import PeriodicAcoustic.Class44DoubleOptical
import PeriodicAcoustic.Class44NormalizedRowDerivatives

/-! Mixed Cartesian derivative budgets give vertical levels in the
first-transverse optical coordinates. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus

namespace PeriodicAcoustic.Class44

open Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem realCoordinateDeriv_iterate_smooth (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (j : Fin 3) (k : ℕ) :
    SmoothPeriodicScalar (fun x => (((realCoordinateDeriv j)^[k] f) x : ℂ)) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply',← coordinateDeriv_ofReal _ ih j]
    exact ih.coordinateDerivative j

private theorem coordinateDeriv_iterate_ofReal (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (j : Fin 3) (k : ℕ) :
    (coordinateDeriv j)^[k] (fun x => (f x : ℂ)) =
      fun x => (((realCoordinateDeriv j)^[k] f) x : ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact coordinateDeriv_ofReal _ (realCoordinateDeriv_iterate_smooth f hf j k) j

/-- The Cartesian mixed derivative, taking the axial derivatives first. -/
def firstOpticalMixedDerivative (β : Cell → ℝ) (a k : ℕ) : Cell → ℝ :=
  (realCoordinateDeriv 2)^[k] ((realCoordinateDeriv 0)^[a] β)

/-- The vertical order zero member of the mixed budget is the axial
budget used by the signed comparison. -/
theorem axialDerivativesBounded_of_firstOpticalMixedBudget (β : Cell → ℝ) {n : ℕ} {B : ℝ}
    (cap : Fin (n+1) → ℝ) (hcap : ∀ a, cap a ≤ B)
    (hB : ∀ (a : Fin (n+1)) x, |firstOpticalMixedDerivative β a.val 0 x| ≤ cap a) :
    AxialDerivativesBounded n B β := by
  intro a ha x
  let i : Fin (n+1) := ⟨a,Nat.lt_succ_of_le ha⟩
  exact (hB i x).trans (hcap i)

theorem firstOpticalMixedDerivative_smooth (β : Cell → ℝ)
    (hβ : SmoothPeriodicScalar (fun x => (β x : ℂ))) (a k : ℕ) :
    SmoothPeriodicScalar (fun x => (firstOpticalMixedDerivative β a k x : ℂ)) :=
  realCoordinateDeriv_iterate_smooth _ (realCoordinateDeriv_iterate_smooth β hβ 0 a) 2 k

/-- The vertical derivative level of the profile after the first optical
transport and a specified number of axial derivatives. -/
def firstOpticalMixedLevel {J : ℝ → ℝ} (C : AxialOpticalChart J) (β : Cell → ℝ)
    (hβ : SmoothPeriodicScalar (fun x => (β x : ℂ))) (a k : ℕ) : C(Cell,ℂ) :=
  axialVerticalDerivativeProfile (fun x => (((realCoordinateDeriv 0)^[a]
    (firstOpticalTransport C β)) x : ℂ))
    (realCoordinateDeriv_iterate_smooth _ (firstOpticalTransport_smooth C hβ) 0 a) k

theorem firstOpticalMixedLevel_zero {J : ℝ → ℝ} (C : AxialOpticalChart J) (β : Cell → ℝ)
    (hβ : SmoothPeriodicScalar (fun x => (β x : ℂ))) (a : ℕ) (x : Cell) :
    firstOpticalMixedLevel C β hβ a 0 x =
      (((realCoordinateDeriv 0)^[a] (firstOpticalTransport C β)) x : ℂ) := rfl

/-- The actual optical-coordinate level is the transported Cartesian
mixed derivative with the same orders. -/
theorem firstOpticalMixedLevel_apply {J : ℝ → ℝ} (C : AxialOpticalChart J) (β : Cell → ℝ)
    (hβ : SmoothPeriodicScalar (fun x => (β x : ℂ))) (a k : ℕ) (x : Cell) :
    firstOpticalMixedLevel C β hβ a k x =
      (firstOpticalTransport C (firstOpticalMixedDerivative β a k) x : ℂ) := by
  unfold firstOpticalMixedLevel
  rw [axialVerticalDerivativeProfile_apply,coordinateDeriv_iterate_ofReal _
    (realCoordinateDeriv_iterate_smooth _ (firstOpticalTransport_smooth C hβ) 0 a)]
  simp only [firstOpticalMixedDerivative,
    realCoordinateDeriv_iterate_firstOpticalTransport C _ 0 (by decide),
    realCoordinateDeriv_iterate_firstOpticalTransport C _ 2 (by decide)]

theorem firstOpticalMixedLevel_hasDerivAt {J : ℝ → ℝ} (C : AxialOpticalChart J) (β : Cell → ℝ)
    (hβ : SmoothPeriodicScalar (fun x => (β x : ℂ))) (a k : ℕ)
    (u X : UnitAddCircle) (t : ℝ) :
    HasDerivAt (fun v : ℝ => firstOpticalMixedLevel C β hβ a k ![u,X,(v : UnitAddCircle)])
      (firstOpticalMixedLevel C β hβ a (k+1) ![u,X,(t : UnitAddCircle)]) t :=
  axialVerticalDerivativeProfile_hasDerivAt _ _ k u X t

theorem firstOpticalMixedLevel_bound {J : ℝ → ℝ} (C : AxialOpticalChart J) (β : Cell → ℝ)
    (hβ : SmoothPeriodicScalar (fun x => (β x : ℂ))) (a k : ℕ) {B : ℝ}
    (hB : ∀ x, |firstOpticalMixedDerivative β a k x| ≤ B) (x : Cell) :
    ‖firstOpticalMixedLevel C β hβ a k x‖ ≤ B := by
  rw [firstOpticalMixedLevel_apply,Complex.norm_real,Real.norm_eq_abs]
  exact hB _

/-- A fixed first mode of the optical derivative is precisely the
weighted Cartesian moment of the source derivative. -/
theorem firstTransverseMode_firstOpticalMixedLevel {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (hJ : Function.Periodic J 1) (hJc : Continuous J) (hJp : ∀ t, 0 < J t)
    (β : Cell → ℝ) (hβ : SmoothPeriodicScalar (fun x => (β x : ℂ))) (a k : ℕ)
    (h : ℤ) (p : UnitAddCircle × UnitAddCircle) :
    firstTransverseMode (firstOpticalMixedLevel C β hβ a k) h p =
      ∫ X : UnitAddCircle, firstOpticalWeight C hJ h X *
        (firstOpticalMixedDerivative β a k ![p.1,X,p.2] : ℂ) := by
  let G := firstOpticalMixedDerivative β a k
  have hG : Continuous G := by
    simpa only [Function.comp_def,Complex.ofReal_re] using
      Complex.continuous_re.comp (firstOpticalMixedDerivative_smooth β hβ a k).continuous
  simp only [firstTransverseMode,fourierCoeff,smul_eq_mul,firstOpticalMixedLevel_apply]
  exact firstOpticalFourierMoment_eq C hJ hJc hJp G hG p.1 p.2 h

/-- Uniform fixed-mode cancellation of the actual optical derivatives
follows from the same weighted moment hypothesis on the Cartesian data. -/
theorem tendstoUniformly_firstTransverseMode_firstOpticalMixedLevel {ι : Type*} (l : Filter ι)
    {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (hJ : Function.Periodic J 1) (hJc : Continuous J) (hJp : ∀ t, 0 < J t)
    (β : ι → Cell → ℝ) (hβ : ∀ i, SmoothPeriodicScalar (fun x => (β i x : ℂ)))
    (a k : ℕ) (h : ℤ)
    (hVan : TendstoUniformly (fun i (p : UnitAddCircle × UnitAddCircle) =>
      ∫ X : UnitAddCircle, firstOpticalWeight C hJ h X *
        (firstOpticalMixedDerivative (β i) a k ![p.1,X,p.2] : ℂ)) 0 l) :
    TendstoUniformly (fun i p => firstTransverseMode (firstOpticalMixedLevel C (β i) (hβ i) a k) h p) 0 l := by
  simpa only [firstTransverseMode_firstOpticalMixedLevel C hJ hJc hJp] using hVan

end PeriodicAcoustic.Class44
