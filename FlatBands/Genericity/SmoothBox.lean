import FlatBands.Genericity.SmoothFields
import FlatBands.Genericity.Box

open MeasureTheory Set UnitAddTorus
open scoped Topology ENNReal ComplexConjugate ContDiff
noncomputable section
local instance genericSmoothBoxMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

namespace FlatBands.TorusFibre.SmoothField
open FlatBands.FourierTorus
variable {n : ℕ} {m : WithTop ℕ∞}

/-- A real scalar multiple of a smooth symmetric coefficient. -/
def scale (A : SmoothField n m) (r : ℝ) : SmoothField n m where
  entries i j := (r : ℂ) • A.entries i j
  real_entries i j x := by
    simp [ContinuousMap.smul_apply, smul_eq_mul, A.real_entries]
  symm_entries i j := by rw [A.symm_entries i j]
  smooth_entries i j := (A.smooth_entries i j).const_smul (r : ℂ)

@[simp] theorem scale_one (A : SmoothField n m) : A.scale 1 = A := by
  apply SmoothField.ext
  funext i j
  simp [scale]

private theorem jet_scale (A : SmoothField n m) (r : ℝ) (i j : Fin n) (q : Order m) :
    jet (A.scale r) i j q = (r : ℂ) • jet A i j q := by
  apply ContinuousMap.ext
  intro x
  change iteratedFDeriv ℝ q.val ((r : ℂ) • periodicLift (A.entries i j)) x.val =
    (r : ℂ) • iteratedFDeriv ℝ q.val (periodicLift (A.entries i j)) x.val
  exact iteratedFDeriv_const_smul_apply
    (((A.smooth_entries i j).of_le q.property.2).contDiffAt)

/-- The affine field `r A + s I`. -/
def affine (A : SmoothField n m) (r s : ℝ) : SmoothField n m := (A.scale r).shift s

@[simp] theorem affine_one_zero (A : SmoothField n m) : A.affine 1 0 = A := by
  simp [affine]

theorem field_affine (A : SmoothField n m) (r s : ℝ) :
    (A.affine r s).field = shiftField (scaleField r A.field) s := by
  rw [affine, field_shift]
  congr 1

theorem continuous_affine (A : SmoothField n m) :
    Continuous (fun p : ℝ × ℝ => A.affine p.1 p.2) := by
  apply continuous_induced_rng.mpr
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) • A.entries i j +
      ContinuousMap.const _ (if i = j then (p.2 : ℂ) else 0))
    apply Continuous.add
    · exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_const
    · apply Continuous.comp ContinuousMap.continuous_const'
      by_cases h : i = j
      · simpa [h, Function.comp_def] using Complex.continuous_ofReal.comp (continuous_snd (X := ℝ) (Y := ℝ))
      · simp [h, continuous_const]
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    apply continuous_pi
    intro q
    change Continuous (fun p : ℝ × ℝ => jet ((A.scale p.1).shift p.2) i j q)
    simp_rw [jet_shift, jet_scale]
    exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_const

end FlatBands.TorusFibre.SmoothField

namespace FlatBands.TorusFibre

/-- The exact no-flat locus in a prescribed ellipticity box, with the relative C^m topology. -/
theorem generic_noFlat_Cm_box {n : ℕ} (m : WithTop ℕ∞) (j : Fin n) (V : RealPotential n)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let f := SmoothField.field (n := n) (m := m)
    Dense (physicalNoFlat j V (fun x : BoxSpace f a b => f x.val)) ∧
      IsGδ (physicalNoFlat j V (fun x : BoxSpace f a b => f x.val)) :=
  generic_noFlat_box j V SmoothField.field SmoothField.continuous_field SmoothField.affine
    SmoothField.continuous_affine SmoothField.affine_one_zero SmoothField.field_affine ha hab

end FlatBands.TorusFibre
