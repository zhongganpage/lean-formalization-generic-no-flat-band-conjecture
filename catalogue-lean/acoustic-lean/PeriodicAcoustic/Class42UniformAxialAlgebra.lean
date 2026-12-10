import PeriodicAcoustic.Class39OpticalDerivativeBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Uniform axial budgets for products and powers of positive profiles. -/

noncomputable section

open Function UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class42

open Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem realAxialSmoothDeriv {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) :
    SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 u x : ℂ)) :=
  coordinateDeriv_ofReal u hu 0 ▸ hu.coordinateDerivative 0

private theorem realAxialHasDerivAt {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (x : Cell) :
    HasDerivAt (fun t : ℝ => u (x+coordinateShift 0 t)) (realCoordinateDeriv 0 u x) 0 := by
  have h := hu.hasDerivAt_translate x 0 0
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal u hu 0] at h
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h

private theorem realAxialDeriv_mul {u v : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hv : SmoothPeriodicScalar (fun x => (v x : ℂ))) :
    realCoordinateDeriv 0 (u*v) = realCoordinateDeriv 0 u*v+u*realCoordinateDeriv 0 v := by
  funext x
  have h := ((realAxialHasDerivAt hu x).mul (realAxialHasDerivAt hv x)).deriv
  rw [coordinateShift_zero,add_zero] at h
  exact h

private theorem realAxialDeriv_add {u v : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hv : SmoothPeriodicScalar (fun x => (v x : ℂ))) :
    realCoordinateDeriv 0 (u+v) = realCoordinateDeriv 0 u+realCoordinateDeriv 0 v := by
  funext x
  exact ((realAxialHasDerivAt hu x).add (realAxialHasDerivAt hv x)).deriv

private theorem realAxialIterate_add {u v : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hv : SmoothPeriodicScalar (fun x => (v x : ℂ))) (n : ℕ) :
    (realCoordinateDeriv 0)^[n] (u+v) =
      (realCoordinateDeriv 0)^[n] u+(realCoordinateDeriv 0)^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,realAxialDeriv_add hu hv,ih (realAxialSmoothDeriv hu) (realAxialSmoothDeriv hv),
      Function.iterate_succ_apply,Function.iterate_succ_apply]

private theorem realAxialSmoothMul {u v : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hv : SmoothPeriodicScalar (fun x => (v x : ℂ))) :
    SmoothPeriodicScalar (fun x => ((u*v) x : ℂ)) := by
  simp only [Pi.mul_apply,Complex.ofReal_mul]
  exact hu.mul hv

private theorem uniformBudget_nonneg {N : ℕ} {B : ℝ} {u : Cell → ℝ}
    (h : AxialDerivativesBounded N B u) : 0 ≤ B :=
  (abs_nonneg _).trans (h 0 (Nat.zero_le _) 0)

private theorem uniformBudget_deriv {N : ℕ} {B : ℝ} {u : Cell → ℝ}
    (h : AxialDerivativesBounded (N+1) B u) :
    AxialDerivativesBounded N B (realCoordinateDeriv 0 u) := by
  intro k hk x
  rw [← Function.iterate_succ_apply]
  exact h (k+1) (Nat.succ_le_succ hk) x

/-- Two varying coefficients with axial budgets have a product budget
depending only on those budgets and the derivative order. -/
theorem axialDerivativesBounded_mul_uniform (N : ℕ) {A B : ℝ} {u v : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    (hv : SmoothPeriodicScalar (fun x => (v x : ℂ)))
    (hU : AxialDerivativesBounded N A u) (hV : AxialDerivativesBounded N B v) :
    AxialDerivativesBounded N ((2:ℝ)^N*A*B) (u*v) := by
  have hA := uniformBudget_nonneg hU
  have hB := uniformBudget_nonneg hV
  induction N generalizing u v with
  | zero =>
    intro k hk x
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp only [Function.iterate_zero_apply,Pi.mul_apply,abs_mul,pow_zero,one_mul]
    exact mul_le_mul (hU 0 le_rfl x) (hV 0 le_rfl x) (abs_nonneg _) hA
  | succ N ih =>
    intro k hk x
    have hU₀ : AxialDerivativesBounded N A u := fun l hl y => hU l (hl.trans (Nat.le_succ _)) y
    have hV₀ : AxialDerivativesBounded N B v := fun l hl y => hV l (hl.trans (Nat.le_succ _)) y
    rcases lt_or_eq_of_le hk with h | rfl
    · refine (ih hu hv hU₀ hV₀ k (Nat.le_of_lt_succ h) x).trans ?_
      rw [pow_succ]
      nlinarith only [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) N) (mul_nonneg hA hB)]
    · rw [Function.iterate_succ_apply,realAxialDeriv_mul hu hv,
        realAxialIterate_add (realAxialSmoothMul (realAxialSmoothDeriv hu) hv)
          (realAxialSmoothMul hu (realAxialSmoothDeriv hv)),Pi.add_apply]
      refine (abs_add_le _ _).trans ?_
      calc
        _ ≤ (2:ℝ)^N*A*B+(2:ℝ)^N*A*B :=
          add_le_add (ih (realAxialSmoothDeriv hu) hv (uniformBudget_deriv hU) hV₀ N le_rfl x)
            (ih hu (realAxialSmoothDeriv hv) hU₀ (uniformBudget_deriv hV) N le_rfl x)
        _ = (2:ℝ)^(N+1)*A*B := by rw [pow_succ]; ring

/-- The exact budget for multiplication by a real constant. -/
theorem axialDerivativesBounded_realScale {N : ℕ} {B : ℝ} {u : Cell → ℝ}
    (h : AxialDerivativesBounded N B u) (r : ℝ) :
    AxialDerivativesBounded N (|r| * B) (fun x => r*u x) := by
  have he (n : ℕ) : (realCoordinateDeriv 0)^[n] (fun x => r*u x) =
      fun x => r*(realCoordinateDeriv 0)^[n] u x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      funext x
      exact deriv_const_mul_field r
  intro n hn x
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_left (h n hn x) (abs_nonneg _)

/-- A real power of a positive smooth physical profile is smooth. -/
theorem smoothPeriodicScalar_rpow_of_pos {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (hPos : ∀ x, 0 < u x) (s : ℝ) :
    SmoothPeriodicScalar (fun x => (((u x)^s : ℝ) : ℂ)) := by
  have hf : ContDiff ℝ ∞ (u ∘ torusProjection) := by
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      Complex.reCLM.contDiff.comp hu
  exact Complex.ofRealCLM.contDiff.comp
    (hf.rpow_const_of_ne (fun x => (hPos (torusProjection x)).ne'))

private theorem realAxialDeriv_rpow {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (hPos : ∀ x, 0 < u x) (s : ℝ) :
    realCoordinateDeriv 0 (fun x => (u x)^s) =
      fun x => s*(((u x)^(s-1))*realCoordinateDeriv 0 u x) := by
  funext x
  have hx : u (x+coordinateShift 0 (0:ℝ)) ≠ 0 ∨ 1 ≤ s := Or.inl (hPos _).ne'
  have h := ((realAxialHasDerivAt hu x).rpow_const hx).deriv
  rw [coordinateShift_zero,add_zero] at h
  exact h.trans (by ring)

/-- A uniform finite-order budget for powers of profiles in a positive
interval. Each successor uses the chain rule and the product budget. -/
def axialPositivePowerBudget (a B : ℝ) : ℕ → ℝ → ℝ
  | 0, s => max (a^s) (B^s)
  | n+1, s => max (max (a^s) (B^s)) (|s| * ((2:ℝ)^n*axialPositivePowerBudget a B n (s-1)*B))

/-- Positive profiles with a common floor and axial budget have
uniform axial derivative bounds after taking any fixed real power. -/
theorem axialDerivativesBounded_rpow_uniform {a B : ℝ} (ha : 0 < a) (N : ℕ) :
    ∀ (s : ℝ) (u : Cell → ℝ), SmoothPeriodicScalar (fun x => (u x : ℂ)) →
      (∀ x, a ≤ u x) → AxialDerivativesBounded N B u →
        AxialDerivativesBounded N (axialPositivePowerBudget a B N s) (fun x => (u x)^s) := by
  have hZero (s : ℝ) (u : Cell → ℝ) (hFloor : ∀ x, a ≤ u x)
      (hCap : ∀ x, u x ≤ B) (x : Cell) : |(u x)^s| ≤ max (a^s) (B^s) := by
    have hPos : 0 < u x := ha.trans_le (hFloor x)
    rw [abs_of_pos (Real.rpow_pos_of_pos hPos _)]
    rcases le_total 0 s with hs | hs
    · exact (Real.rpow_le_rpow hPos.le (hCap x) hs).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos ha (hFloor x) hs).trans (le_max_left _ _)
  induction N with
  | zero =>
    intro s u hu hFloor hBudget k hk x
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact hZero s u hFloor (fun y => (le_abs_self _).trans (hBudget 0 le_rfl y)) x
  | succ N ih =>
    intro s u hu hFloor hBudget k hk x
    have hCap (y : Cell) : u y ≤ B := (le_abs_self _).trans (hBudget 0 (Nat.zero_le _) y)
    have hPos (y : Cell) := ha.trans_le (hFloor y)
    have h₀ : AxialDerivativesBounded N B u := fun l hl y => hBudget l (hl.trans (Nat.le_succ _)) y
    have hPow := ih (s-1) u hu hFloor h₀
    have hMul := axialDerivativesBounded_mul_uniform N (smoothPeriodicScalar_rpow_of_pos hu hPos (s-1))
      (realAxialSmoothDeriv hu) hPow (uniformBudget_deriv hBudget)
    have hScaled := axialDerivativesBounded_realScale hMul s
    cases k with
    | zero =>
      exact (hZero s u hFloor hCap x).trans (le_max_left _ _)
    | succ k =>
      rw [Function.iterate_succ_apply,realAxialDeriv_rpow hu hPos s]
      exact (hScaled k (Nat.le_of_succ_le_succ hk) x).trans (le_max_right _ _)

/-- Uniform weighted-pullback constants from a common inverse-Jacobian budget. -/
def axialWeightedPullbackBudget (M : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => max 1 (2*(2:ℝ)^n*M*axialWeightedPullbackBudget M n)

/-- A weighted optical pullback has an axial budget that depends only on
the order and the budgets of the inverse Jacobian, weight, and source.
The estimate allows the chart, weight, and source to vary together. -/
theorem axialOpticalWeightedPullback_axialDerivativesBounded_uniform
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J)
    (hJ : ∀ x : Phase, J (torusProjection x) = j (x 0)) (hjpos : ∀ t, 0 < j t)
    (hJs : SmoothPeriodicScalar (fun x => ((J x)⁻¹ : ℝ))) (N : ℕ) {M A B : ℝ}
    (hInv : AxialDerivativesBounded N M (fun x => (J x)⁻¹)) :
    ∀ (w u : Cell → ℝ), SmoothPeriodicScalar (fun x => (w x : ℂ)) →
      SmoothPeriodicScalar (fun x => (u x : ℂ)) →
      AxialDerivativesBounded N A w → AxialDerivativesBounded N B u →
      AxialDerivativesBounded N (axialWeightedPullbackBudget M N*A*B)
        (axialOpticalWeightedPullback D.ψ w u) := by
  let Ji : Cell → ℝ := fun x => (J x)⁻¹
  have hdiv (v : Cell → ℝ) : v/J = v*Ji := by
    funext x
    exact div_eq_mul_inv (v x) (J x)
  have hZero {n : ℕ} {A' B' : ℝ} {w u : Cell → ℝ}
      (hW : AxialDerivativesBounded n A' w) (hU : AxialDerivativesBounded n B' u) (x : Cell) :
      |axialOpticalWeightedPullback D.ψ w u x| ≤ A'*B' := by
    rw [axialOpticalWeightedPullback,abs_mul]
    exact mul_le_mul (hW 0 (Nat.zero_le _) _) (hU 0 (Nat.zero_le _) _)
      (abs_nonneg _) (uniformBudget_nonneg hW)
  induction N generalizing A B with
  | zero =>
    intro w u hw hu hW hU k hk x
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa only [Function.iterate_zero_apply,axialWeightedPullbackBudget,one_mul] using hZero hW hU x
  | succ N ih =>
    intro w u hw hu hW hU k hk x
    have hA := uniformBudget_nonneg hW
    have hB := uniformBudget_nonneg hU
    have hW₀ : AxialDerivativesBounded N A w := fun l hl y => hW l (hl.trans (Nat.le_succ _)) y
    have hU₀ : AxialDerivativesBounded N B u := fun l hl y => hU l (hl.trans (Nat.le_succ _)) y
    have hInv₀ : AxialDerivativesBounded N M Ji := fun l hl y => hInv l (hl.trans (Nat.le_succ _)) y
    have hWD := realAxialSmoothDeriv hw
    have hUD := realAxialSmoothDeriv hu
    let w₀ := realCoordinateDeriv 0 w*Ji
    let w₁ := w*Ji
    have hw₀ : SmoothPeriodicScalar (fun x => (w₀ x : ℂ)) := realAxialSmoothMul hWD hJs
    have hw₁ : SmoothPeriodicScalar (fun x => (w₁ x : ℂ)) := realAxialSmoothMul hw hJs
    have h₀ := ih hInv₀ w₀ u hw₀ hu
      (axialDerivativesBounded_mul_uniform N hWD hJs (uniformBudget_deriv hW) hInv₀) hU₀
    have h₁ := ih hInv₀ w₁ (realCoordinateDeriv 0 u) hw₁ hUD
      (axialDerivativesBounded_mul_uniform N hw hJs hW₀ hInv₀) (uniformBudget_deriv hU)
    cases k with
    | zero =>
      refine (hZero hW hU x).trans ?_
      simpa only [axialWeightedPullbackBudget,mul_assoc,one_mul] using
        mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (2*(2:ℝ)^N*M*axialWeightedPullbackBudget M N))
          (mul_nonneg hA hB)
    | succ k =>
      rw [Function.iterate_succ_apply,axialOpticalWeightedPullback_deriv D hJ hjpos w u hw hu,
        hdiv (realCoordinateDeriv 0 w),hdiv w]
      rw [realAxialIterate_add
        (axialOpticalWeightedPullback_smooth D.ψ D.smooth_inverse w₀ u hw₀ hu)
        (axialOpticalWeightedPullback_smooth D.ψ D.smooth_inverse w₁ (realCoordinateDeriv 0 u) hw₁ hUD),
        Pi.add_apply]
      have hk₀ := Nat.le_of_succ_le_succ hk
      refine (abs_add_le _ _).trans ((add_le_add (h₀ k hk₀ x) (h₁ k hk₀ x)).trans ?_)
      calc
        _ = (2*(2:ℝ)^N*M*axialWeightedPullbackBudget M N)*(A*B) := by ring
        _ ≤ _ := by
          simpa only [axialWeightedPullbackBudget,mul_assoc] using
            mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (2*(2:ℝ)^N*M*axialWeightedPullbackBudget M N))
              (mul_nonneg hA hB)

end PeriodicAcoustic.Class42
