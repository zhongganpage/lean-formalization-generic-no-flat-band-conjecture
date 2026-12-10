import PeriodicAcoustic.AxialOpticalChart

/-! The exact triangular mass chart from successive conditional
unit-mean primitives on the original period. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace PeriodicAcoustic.Class69

def verticalMass (ρ : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1, ρ t x y

def axialMass (ρ : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, verticalMass ρ t x

theorem verticalMass_pos (ρ : ℝ → ℝ → ℝ → ℝ)
    (hρ : ∀ t x, Continuous (ρ t x)) (hpos : ∀ t x y, 0 < ρ t x y) (t x : ℝ) :
    0 < verticalMass ρ t x :=
  intervalIntegral.intervalIntegral_pos_of_pos ((hρ t x).intervalIntegrable _ _)
    (hpos t x) zero_lt_one

theorem axialMass_pos (ρ : ℝ → ℝ → ℝ → ℝ)
    (hρ : ∀ t x, Continuous (ρ t x)) (hm : ∀ t, Continuous (verticalMass ρ t))
    (hpos : ∀ t x y, 0 < ρ t x y) (t : ℝ) : 0 < axialMass ρ t :=
  intervalIntegral.intervalIntegral_pos_of_pos ((hm t).intervalIntegrable _ _)
    (verticalMass_pos ρ hρ hpos t) zero_lt_one

theorem verticalMass_time_periodic (ρ : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ x y, Function.Periodic (fun t => ρ t x y) 1) (x : ℝ) :
    Function.Periodic (fun t => verticalMass ρ t x) 1 := by
  intro t
  exact intervalIntegral.integral_congr (fun y _ => h x y t)

theorem verticalMass_horizontal_periodic (ρ : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ t y, Function.Periodic (fun x => ρ t x y) 1) (t : ℝ) :
    Function.Periodic (verticalMass ρ t) 1 := by
  intro x
  exact intervalIntegral.integral_congr (fun y _ => h t y x)

theorem axialMass_periodic (ρ : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ x y, Function.Periodic (fun t => ρ t x y) 1) :
    Function.Periodic (axialMass ρ) 1 := by
  intro t
  exact intervalIntegral.integral_congr (fun x _ => verticalMass_time_periodic ρ h x t)

/-- Three normalized one-dimensional charts encode the exact
conditional mass transport in the source. -/
structure TriangularMassChart (ρ : ℝ → ℝ → ℝ → ℝ) where
  axial : AxialOpticalChart (axialMass ρ)
  horizontal : ∀ t, AxialOpticalChart (fun x => verticalMass ρ t x / axialMass ρ t)
  vertical : ∀ t x, AxialOpticalChart (fun y => ρ t x y / verticalMass ρ t x)

def triangularMassChart (ρ : ℝ → ℝ → ℝ → ℝ)
    (hρ : ∀ t x, ContDiff ℝ ∞ (ρ t x))
    (hm : ∀ t, ContDiff ℝ ∞ (verticalMass ρ t))
    (hM : ContDiff ℝ ∞ (axialMass ρ))
    (hpos : ∀ t x y, 0 < ρ t x y)
    (ht : ∀ x y, Function.Periodic (fun t => ρ t x y) 1)
    (hx : ∀ t y, Function.Periodic (fun x => ρ t x y) 1)
    (hy : ∀ t x, Function.Periodic (ρ t x) 1)
    (hnormal : (∫ t in (0:ℝ)..1, axialMass ρ t) = 1) :
    TriangularMassChart ρ := by
  have hpos₁ := verticalMass_pos ρ (fun t x => (hρ t x).continuous) hpos
  have hpos₀ := axialMass_pos ρ (fun t x => (hρ t x).continuous)
    (fun t => (hm t).continuous) hpos
  refine ⟨axialChartOfMeanOne _ hM hpos₀ (axialMass_periodic ρ ht) hnormal, ?_, ?_⟩
  · intro t
    apply axialChartOfMeanOne
    · exact (hm t).div contDiff_const (fun _ => (hpos₀ t).ne')
    · exact fun x => div_pos (hpos₁ t x) (hpos₀ t)
    · exact fun x => congrArg (fun r => r/axialMass ρ t)
        (verticalMass_horizontal_periodic ρ hx t x)
    · rw [intervalIntegral.integral_div]
      exact div_self (hpos₀ t).ne'
  · intro t x
    apply axialChartOfMeanOne
    · exact (hρ t x).div contDiff_const (fun _ => (hpos₁ t x).ne')
    · exact fun y => div_pos (hpos t x y) (hpos₁ t x)
    · exact fun y => congrArg (fun r => r/verticalMass ρ t x) (hy t x y)
    · rw [intervalIntegral.integral_div]
      exact div_self (hpos₁ t x).ne'

/-- Inversion is successive in the three coordinates. -/
def TriangularMassChart.equiv {ρ : ℝ → ℝ → ℝ → ℝ}
    (C : TriangularMassChart ρ) : (ℝ × ℝ × ℝ) ≃ (ℝ × ℝ × ℝ) where
  toFun p := (C.axial.map p.1, (C.horizontal p.1).map p.2.1, (C.vertical p.1 p.2.1).map p.2.2)
  invFun p :=
    let t := C.axial.map.symm p.1
    let x := (C.horizontal t).map.symm p.2.1
    (t,x,(C.vertical t x).map.symm p.2.2)
  left_inv := by
    rintro ⟨t,x,y⟩
    dsimp only
    rw [C.axial.map.symm_apply_apply,(C.horizontal t).map.symm_apply_apply,
      (C.vertical t x).map.symm_apply_apply]
  right_inv := by rintro ⟨t,x,y⟩; simp

/-- The exact cumulative formula for each physical coordinate. -/
theorem TriangularMassChart.equiv_apply {ρ : ℝ → ℝ → ℝ → ℝ} (C : TriangularMassChart ρ)
    (t x y : ℝ) :
    C.equiv (t,x,y) =
      (∫ s in 0..t, axialMass ρ s,
       (∫ s in 0..x, verticalMass ρ t s) / axialMass ρ t,
       (∫ s in 0..y, ρ t x s) / verticalMass ρ t x) := by
  change (C.axial.map t, (C.horizontal t).map x, (C.vertical t x).map y) = _
  rw [C.axial.integral_eq,(C.horizontal t).integral_eq,(C.vertical t x).integral_eq,
    intervalIntegral.integral_div,intervalIntegral.integral_div]

theorem triangularMass_diagonal_product {ρ : ℝ → ℝ → ℝ → ℝ} (t x y : ℝ)
    (h₀ : axialMass ρ t ≠ 0) (h₁ : verticalMass ρ t x ≠ 0) :
    axialMass ρ t * (verticalMass ρ t x / axialMass ρ t) *
      (ρ t x y / verticalMass ρ t x) = ρ t x y := by
  field_simp

/-- The physical map commutes with an arbitrary integer translation
in the three coordinates. The proof uses the exact conditional marginals. -/
theorem TriangularMassChart.equiv_add_int {ρ : ℝ → ℝ → ℝ → ℝ}
    (C : TriangularMassChart ρ)
    (ht : ∀ t x y (n : ℤ), ρ (t+n) x y = ρ t x y)
    (hx : ∀ t x y (n : ℤ), ρ t (x+n) y = ρ t x y)
    (t x y : ℝ) (a b c : ℤ) :
    C.equiv (t+a,x+b,y+c) =
      ((C.equiv (t,x,y)).1+a,(C.equiv (t,x,y)).2.1+b,(C.equiv (t,x,y)).2.2+c) := by
  have hmt (r : ℝ) : verticalMass ρ (t+a) r = verticalMass ρ t r :=
    intervalIntegral.integral_congr (fun z _ => ht t r z a)
  have hmx : verticalMass ρ (t+a) (x+b) = verticalMass ρ t x :=
    intervalIntegral.integral_congr (fun z _ =>
      (ht t (x+b) z a).trans (hx t x z b))
  have hM : axialMass ρ (t+a) = axialMass ρ t :=
    intervalIntegral.integral_congr (fun r _ => hmt r)
  have hHorizontal : (C.horizontal (t+a)).map x = (C.horizontal t).map x := by
    rw [(C.horizontal (t+a)).integral_eq,(C.horizontal t).integral_eq]
    exact intervalIntegral.integral_congr (fun s _ => by rw [hmt s,hM])
  have hVertical : (C.vertical (t+a) (x+b)).map y = (C.vertical t x).map y := by
    rw [(C.vertical (t+a) (x+b)).integral_eq,(C.vertical t x).integral_eq]
    exact intervalIntegral.integral_congr (fun s _ => by
      rw [ht t (x+b) s a,hx t x s b,hmx])
  change (C.axial.map (t+a),(C.horizontal (t+a)).map (x+b),
      (C.vertical (t+a) (x+b)).map (y+c)) =
    (C.axial.map t+a,(C.horizontal t).map x+b,(C.vertical t x).map y+c)
  rw [C.axial.forward_add_int,(C.horizontal (t+a)).forward_add_int,
    (C.vertical (t+a) (x+b)).forward_add_int,hHorizontal,hVertical]

end PeriodicAcoustic.Class69
