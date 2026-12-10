import PeriodicAcoustic.Class69MassChartDisplacements

/-! The harmonic-mean axial coordinate is a smooth triangular
mass chart preserving each marked transverse coordinate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace PeriodicAcoustic.Class71

open Class69

/-- Here the fiber coordinate is the last argument. -/
def opticalHarmonicMean (b : ℝ → ℝ → ℝ → ℝ) (y z : ℝ) : ℝ :=
  (verticalMass (fun y z t => (b y z t)⁻¹) y z)⁻¹

def opticalNormalizedDensity (b : ℝ → ℝ → ℝ → ℝ) (y z t : ℝ) : ℝ :=
  opticalHarmonicMean b y z / b y z t

theorem opticalHarmonicMean_pos (b : ℝ → ℝ → ℝ → ℝ)
    (hc : ∀ y z, Continuous (b y z)) (hp : ∀ y z t, 0 < b y z t) (y z : ℝ) :
    0 < opticalHarmonicMean b y z := by
  exact inv_pos.mpr (verticalMass_pos _ (fun r s => (hc r s).inv₀ fun t => (hp r s t).ne')
    (fun r s t => inv_pos.mpr (hp r s t)) y z)

theorem opticalNormalizedDensity_verticalMass (b : ℝ → ℝ → ℝ → ℝ)
    (hc : ∀ y z, Continuous (b y z)) (hp : ∀ y z t, 0 < b y z t) (y z : ℝ) :
    verticalMass (opticalNormalizedDensity b) y z = 1 := by
  simp only [verticalMass,opticalNormalizedDensity,div_eq_mul_inv,intervalIntegral.integral_const_mul,
    opticalHarmonicMean]
  exact inv_mul_cancel₀ (verticalMass_pos _ (fun r s => (hc r s).inv₀ fun t => (hp r s t).ne')
    (fun r s t => inv_pos.mpr (hp r s t)) y z).ne'

theorem opticalNormalizedDensity_axialMass (b : ℝ → ℝ → ℝ → ℝ)
    (hc : ∀ y z, Continuous (b y z)) (hp : ∀ y z t, 0 < b y z t) (y : ℝ) :
    axialMass (opticalNormalizedDensity b) y = 1 := by
  simp only [axialMass,opticalNormalizedDensity_verticalMass b hc hp,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]

theorem opticalNormalizedDensity_mul (b : ℝ → ℝ → ℝ → ℝ)
    (hp : ∀ y z t, 0 < b y z t) (y z t : ℝ) :
    opticalNormalizedDensity b y z t * b y z t = opticalHarmonicMean b y z :=
  div_mul_cancel₀ _ (hp y z t).ne'

theorem opticalHarmonicMean_contDiff (b : ℝ → ℝ → ℝ → ℝ)
    (hs : ContDiff ℝ ∞ (fun x : (ℝ × ℝ) × ℝ => b x.1.1 x.1.2 x.2))
    (hp : ∀ y z t, 0 < b y z t) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => opticalHarmonicMean b x.1 x.2) := by
  have hi := hs.inv (fun x => (hp x.1.1 x.1.2 x.2).ne')
  have hc (y z : ℝ) : Continuous (b y z) :=
    hs.continuous.comp ((continuous_const : Continuous (fun _ : ℝ => (y,z))).prodMk continuous_id)
  have hM (p : ℝ × ℝ) : 0 < verticalMass (fun y z t => (b y z t)⁻¹) p.1 p.2 :=
    verticalMass_pos _ (fun y z => (hc y z).inv₀ fun t => (hp y z t).ne')
      (fun y z t => inv_pos.mpr (hp y z t)) p.1 p.2
  exact (verticalMass_contDiff hi).inv (fun p => (hM p).ne')

theorem opticalNormalizedDensity_contDiff (b : ℝ → ℝ → ℝ → ℝ)
    (hs : ContDiff ℝ ∞ (fun x : (ℝ × ℝ) × ℝ => b x.1.1 x.1.2 x.2))
    (hp : ∀ y z t, 0 < b y z t) :
    ContDiff ℝ ∞ (fun x : (ℝ × ℝ) × ℝ => opticalNormalizedDensity b x.1.1 x.1.2 x.2) :=
  ((opticalHarmonicMean_contDiff b hs hp).comp contDiff_fst).div hs
    (fun x => (hp x.1.1 x.1.2 x.2).ne')

theorem opticalNormalizedDensity_periodicFirst (b : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ z t, Function.Periodic (fun y => b y z t) 1) (z t : ℝ) :
    Function.Periodic (fun y => opticalNormalizedDensity b y z t) 1 := by
  intro y
  have H : verticalMass (fun y z t => (b y z t)⁻¹) (y+1) z =
      verticalMass (fun y z t => (b y z t)⁻¹) y z :=
    verticalMass_time_periodic _ (fun z t y => congrArg Inv.inv (h z t y)) z y
  simp only [opticalNormalizedDensity,opticalHarmonicMean,H,h z t y]

theorem opticalNormalizedDensity_periodicSecond (b : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ y t, Function.Periodic (fun z => b y z t) 1) (y t : ℝ) :
    Function.Periodic (fun z => opticalNormalizedDensity b y z t) 1 := by
  intro z
  have H : verticalMass (fun y z t => (b y z t)⁻¹) y (z+1) =
      verticalMass (fun y z t => (b y z t)⁻¹) y z :=
    verticalMass_horizontal_periodic _ (fun y t z => congrArg Inv.inv (h y t z)) y z
  simp only [opticalNormalizedDensity,opticalHarmonicMean,H,h y t z]

theorem opticalNormalizedDensity_periodicAxial (b : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ y z, Function.Periodic (b y z) 1) (y z : ℝ) :
    Function.Periodic (opticalNormalizedDensity b y z) 1 := by
  intro t
  simp only [opticalNormalizedDensity,h y z t]

def movingAxialOpticalMassChart (b : ℝ → ℝ → ℝ → ℝ)
    (hs : ContDiff ℝ ∞ (fun x : (ℝ × ℝ) × ℝ => b x.1.1 x.1.2 x.2))
    (hp : ∀ y z t, 0 < b y z t)
    (h₁ : ∀ z t, Function.Periodic (fun y => b y z t) 1)
    (h₂ : ∀ y t, Function.Periodic (fun z => b y z t) 1)
    (ht : ∀ y z, Function.Periodic (b y z) 1) :
    TriangularMassChart (opticalNormalizedDensity b) := by
  have hc (y z : ℝ) : Continuous (b y z) :=
    hs.continuous.comp ((continuous_const : Continuous (fun _ : ℝ => (y,z))).prodMk continuous_id)
  exact triangularMassChartOfSmooth _ (opticalNormalizedDensity_contDiff b hs hp)
    (fun y z t => div_pos (opticalHarmonicMean_pos b hc hp y z) (hp y z t))
    (opticalNormalizedDensity_periodicFirst b h₁)
    (opticalNormalizedDensity_periodicSecond b h₂)
    (opticalNormalizedDensity_periodicAxial b ht)
    (by simp only [opticalNormalizedDensity_axialMass b hc hp,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,mul_one])

theorem movingAxialOpticalChart_coordinates (b : ℝ → ℝ → ℝ → ℝ)
    (hc : ∀ y z, Continuous (b y z)) (hp : ∀ y z t, 0 < b y z t)
    (T : TriangularMassChart (opticalNormalizedDensity b)) (y z t : ℝ) :
    T.equiv (y,z,t) = (y,z,∫ v in 0..t, opticalNormalizedDensity b y z v) := by
  rw [T.equiv_apply]
  simp only [opticalNormalizedDensity_axialMass b hc hp,
    opticalNormalizedDensity_verticalMass b hc hp,div_one,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]

theorem movingAxialOpticalChart_axial_derivative (b : ℝ → ℝ → ℝ → ℝ)
    (hc : ∀ y z, Continuous (b y z)) (hp : ∀ y z t, 0 < b y z t)
    (T : TriangularMassChart (opticalNormalizedDensity b)) (y z t : ℝ) :
    HasDerivAt (fun v => (T.equiv (y,z,v)).2.2) (opticalNormalizedDensity b y z t) t := by
  have h : opticalNormalizedDensity b y z t / verticalMass (opticalNormalizedDensity b) y z =
      opticalNormalizedDensity b y z t := by rw [opticalNormalizedDensity_verticalMass b hc hp,div_one]
  exact h ▸ (T.vertical y z).deriv t

end PeriodicAcoustic.Class71
