import PeriodicAcoustic.Class71MovingAxialOpticalChart
import PeriodicAcoustic.Class71WeightedHorizontalForm
import PeriodicAcoustic.Class69CellMassChart
import PeriodicAcoustic.Class37AxialSliceFourier

/-! The harmonic-mean profile on the physical torus is smooth,
stationary, and agrees with the fiber density used by the chart. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ContDiff ENNReal Matrix

namespace PeriodicAcoustic.Class71

open Class37 Class43 Class69

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def opticalAxialLastCoefficient (b : Cell → ℝ) (y z t : ℝ) : ℝ := cellLiftDensity b t y z

theorem opticalAxialLastCoefficient_contDiff (b : Cell → ℝ)
    (hb : ContDiff ℝ ∞ (b ∘ torusProjection)) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => opticalAxialLastCoefficient b p.1.1 p.1.2 p.2) := by
  let q (p : (ℝ × ℝ) × ℝ) := ((p.2,p.1.1),p.1.2)
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_snd.prodMk (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst)
  exact (cellLiftDensity_contDiff b hb).comp hq

def opticalHarmonicTorusValue (b : Cell → ℝ) (x : Cell) : ℝ :=
  (∫ t : UnitAddCircle, (b (axialCirclePoint t (transversePoint x)))⁻¹)⁻¹

private theorem opticalHarmonicTorus_integral (f : UnitAddCircle → ℝ) :
    (∫ r in (0:ℝ)..1, f (r : UnitAddCircle)) = ∫ t : UnitAddCircle, f t := by
  change (∫ r in (0:ℝ)..1, f (r : UnitAddCircle)) = ∫ t, f t ∂AddCircle.haarAddCircle
  simpa only [zero_add,AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] using
    AddCircle.intervalIntegral_preimage (1:ℝ) 0 f

theorem opticalHarmonicTorus_lift (b : Cell → ℝ) (p : Phase) :
    opticalHarmonicTorusValue b (torusProjection p) =
      opticalHarmonicMean (opticalAxialLastCoefficient b) (p 1) (p 2) := by
  unfold opticalHarmonicTorusValue opticalHarmonicMean verticalMass
  rw [← opticalHarmonicTorus_integral]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change (b (axialCirclePoint (t : UnitAddCircle) (transversePoint (torusProjection p))))⁻¹ =
    (b ![(t:UnitAddCircle),(p 1:UnitAddCircle),(p 2:UnitAddCircle)])⁻¹
  congr 2
  funext j
  fin_cases j <;> rfl

theorem opticalHarmonicTorus_contDiff (b : Cell → ℝ)
    (hs : ContDiff ℝ ∞ (b ∘ torusProjection)) (hp : ∀ x, 0 < b x) :
    ContDiff ℝ ∞ (opticalHarmonicTorusValue b ∘ torusProjection) := by
  have h := opticalHarmonicMean_contDiff (opticalAxialLastCoefficient b)
    (opticalAxialLastCoefficient_contDiff b hs) (fun y z t => hp _)
  simp_rw [Function.comp_def,opticalHarmonicTorus_lift]
  exact h.comp ((contDiff_apply ℝ ℝ (1 : Fin 3)).prodMk (contDiff_apply ℝ ℝ 2))

theorem opticalHarmonicTorus_stationary (b : Cell → ℝ) :
    AxiallyStationary (opticalHarmonicTorusValue b) := by
  intro x t
  have hx : transversePoint (x+coordinateShift 0 t) = transversePoint x := by
    funext j
    simp [transversePoint,coordinateShift]
  simp only [opticalHarmonicTorusValue,hx]

theorem opticalHarmonicTorus_pos (b : Cell → ℝ)
    (hs : ContDiff ℝ ∞ (b ∘ torusProjection)) (hp : ∀ x, 0 < b x) (x : Cell) :
    0 < opticalHarmonicTorusValue b x := by
  obtain ⟨p,rfl⟩ := torusProjection_quotient.surjective x
  rw [opticalHarmonicTorus_lift]
  have hc (y z : ℝ) : Continuous (opticalAxialLastCoefficient b y z) :=
    (opticalAxialLastCoefficient_contDiff b hs).continuous.comp
      ((continuous_const : Continuous (fun _ : ℝ => (y,z))).prodMk continuous_id)
  exact opticalHarmonicMean_pos _ hc (fun y z t => hp _) _ _

def opticalHarmonicTorusProfile (b : Cell → ℝ)
    (hs : ContDiff ℝ ∞ (b ∘ torusProjection)) (hp : ∀ x, 0 < b x) : C(Cell,ℝ) :=
  ⟨opticalHarmonicTorusValue b, by
    have h : SmoothPeriodicScalar (fun x => (opticalHarmonicTorusValue b x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (opticalHarmonicTorus_contDiff b hs hp)
    exact Complex.continuous_re.comp h.continuous⟩

theorem opticalHarmonicTorus_chart_mean (b : Cell → ℝ)
    (hs : ContDiff ℝ ∞ (b ∘ torusProjection)) (hp : ∀ x, 0 < b x)
    (y z : ℝ) :
    (∫ t in (0:ℝ)..1,
      opticalHarmonicTorusValue b ![(t : UnitAddCircle),(y : UnitAddCircle),(z : UnitAddCircle)] /
        b ![(t : UnitAddCircle),(y : UnitAddCircle),(z : UnitAddCircle)]) = 1 := by
  have hc (y z : ℝ) : Continuous (opticalAxialLastCoefficient b y z) :=
    (opticalAxialLastCoefficient_contDiff b hs).continuous.comp
      ((continuous_const : Continuous (fun _ : ℝ => (y,z))).prodMk continuous_id)
  have hTuple (t : ℝ) :
      ![(t : UnitAddCircle),(y : UnitAddCircle),(z : UnitAddCircle)] = torusProjection ![t,y,z] := by
    funext j
    fin_cases j <;> rfl
  have hCoeff (t : ℝ) : b (torusProjection ![t,y,z]) = opticalAxialLastCoefficient b y z t := by
    rw [← hTuple t]
    rfl
  simp_rw [hTuple,opticalHarmonicTorus_lift,Matrix.cons_val_one,Matrix.cons_val_two,hCoeff]
  exact opticalNormalizedDensity_verticalMass _ hc (fun y z t => hp _) _ _

end PeriodicAcoustic.Class71
