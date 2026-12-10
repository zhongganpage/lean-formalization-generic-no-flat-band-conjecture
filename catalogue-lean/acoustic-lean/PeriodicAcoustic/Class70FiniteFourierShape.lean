import PeriodicAcoustic.Class70LayeredShapeAlgebra
import PeriodicAcoustic.Class31OpticalFourier

/-! Finite-Fourier closure of the prescribed-axial layered construction
and variation of its literal rectangular shape. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class70

open Class31

theorem finiteRealFourier_stretchedLayeredMatchedField_one
    (α : Cell → ℝ) (v : UnitAddCircle → Fin 2 → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (d ν : ℝ) (R : Field)
    (hα : FiniteRealFourier α)
    (hv : ∀ i, FiniteRealFourier (fun x : Cell => v (x 0) i))
    (hG : ∀ i j, FiniteRealFourier (fun x : Cell => G (x 0) i j))
    (hR : ∀ i j, FiniteRealFourier (fun x => R x i j)) (i j : Fin 3) :
    FiniteRealFourier (fun x => stretchedLayeredMatchedField α (fun _ => 1) v G d ν R x i j) := by
  let S : Fin 3 → ℝ := Fin.cases 1 (fun _ : Fin 2 => d)
  have hB : ∀ l m, FiniteRealFourier (fun x : Cell => layeredBlock 1 (v (x 0)) (G (x 0)) l m) := by
    intro l m
    refine Fin.cases ?_ (fun l => ?_) l <;> refine Fin.cases ?_ (fun m => ?_) m
    · exact FiniteRealFourier.const 1
    · exact hv m
    · exact hv l
    · exact hG l m
  have hCoeff := ((hα.add (FiniteRealFourier.const ν)).mul (hB i j)).sub
    (FiniteRealFourier.const (if i = 0 ∧ j = 0 then ν else 0))
  have h := ((FiniteRealFourier.const (S i)).mul (hCoeff.add (hR i j))).mul
    (FiniteRealFourier.const (S j))
  simpa only [stretchedLayeredMatchedField,div_one,S] using h

def literalLayeredShapeRatio (η t : ℝ) : ℝ :=
  Real.sqrt ((1+η*Real.cos (2*Real.pi*t))/(1-η*Real.cos (2*Real.pi*t)))

/-- At the two designated slices the inverse transverse block has
different marked rectangular moduli for every allowed nonzero contrast. -/
theorem literalLayeredShapeRatio_ne (η : ℝ) (hη : |η| < 1) (hη0 : η ≠ 0) :
    literalLayeredShapeRatio η 0 ≠ literalLayeredShapeRatio η (1/4) := by
  intro h
  have hpos : 0 < 1+η := by
    have := (abs_lt.mp hη).1
    linarith
  have hden : 0 < 1-η := by
    have := (abs_lt.mp hη).2
    linarith
  have hQuarter : 2*Real.pi*(1/4 : ℝ) = Real.pi/2 := by ring
  unfold literalLayeredShapeRatio at h
  rw [mul_zero,Real.cos_zero,mul_one,hQuarter,Real.cos_pi_div_two,mul_zero,add_zero,sub_zero,
    div_self (one_ne_zero' ℝ),Real.sqrt_one] at h
  have hsq := congrArg (fun r : ℝ => r^2) h
  change Real.sqrt ((1+η)/(1-η))^2 = (1:ℝ)^2 at hsq
  rw [Real.sq_sqrt (div_nonneg hpos.le hden.le),one_pow] at hsq
  have he := (div_eq_iff hden.ne').mp hsq
  exact hη0 (by linarith)

end PeriodicAcoustic.Class70
