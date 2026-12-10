import PeriodicAcoustic.CoordinateMeanPath
import PeriodicAcoustic.EtaRationalSchur

/-! In the fixed unmatched geometry, vary only the axial harmonics
depending on the third coordinate. The transverse block and all original
Fourier labels stay fixed. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Inertia.R159

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle))

/-- Real-amplitude version of the same nine stored Fourier labels. -/
def etaTrigTensor (η : ℝ) : TrigTensor :=
  let A := (etaRationalTensor 0).toTrig
  let B := (etaRationalTensor 1).toTrig
  { A with
    amplitude := fun g i j => A.amplitude g i j + (η : ℂ) * (B.amplitude g i j - A.amplitude g i j)
    amplitude_symm := fun g hg i j => by
      rw [A.amplitude_symm g hg i j,B.amplitude_symm g hg i j] }

theorem etaTrigTensor_field (η : ℝ) : (etaTrigTensor η).field = etaField η := by
  let A := (etaRationalTensor 0).toTrig
  let B := (etaRationalTensor 1).toTrig
  have hAB (x : Cell) (i j : Fin 3) :
      (etaTrigTensor η).field x i j = A.field x i j + η * (B.field x i j - A.field x i j) := by
    simp only [etaTrigTensor,TrigTensor.field,A,B,add_mul,sub_mul,Complex.add_re,Complex.sub_re,
      mul_assoc,Complex.re_ofReal_mul]
    have hbg : (etaRationalTensor 1).toTrig.background i j = (etaRationalTensor 0).toTrig.background i j := rfl
    have hfreq : (etaRationalTensor 1).toTrig.frequencies = (etaRationalTensor 0).toTrig.frequencies := rfl
    rw [hbg,hfreq,add_sub_add_left_eq_sub]
    simp only [add_assoc,add_right_inj]
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    ring
  funext x i j
  rw [hAB,show A.field = etaField 0 by simpa [A] using etaRationalTensor_field_eq 0,
    show B.field = etaField 1 by simpa [B] using etaRationalTensor_field_eq 1]
  by_cases h : i = j
  · subst j
    by_cases h₀ : i = 0 <;> by_cases h₁ : i = 1 <;>
      simp [etaField,h₀,h₁]
    all_goals ring
  · simp [etaField,h]

private theorem etaField_update_third (η : ℝ) (x : Cell) (t : UnitAddCircle)
    (i j : Fin 3) (h : ¬ (i = 0 ∧ j = 0)) :
    etaField η (Function.update x 2 t) i j = etaField η x i j := by
  have hc : Class49.cosine (Class49.g 1 0 0) (Function.update x 2 t) =
      Class49.cosine (Class49.g 1 0 0) x := by
    simp [Class49.cosine,mFourier,Fin.prod_univ_three,Class49.g,Function.update_of_ne]
  by_cases hij : i = j
  · subst j
    have hi : i ≠ 0 := fun hi => h ⟨hi,hi⟩
    simp [etaField,hi,hc]
  · simp [etaField,hij]

/-- The prescribed transverse block and all mixed entries are fixed
pointwise along the deformation. -/
theorem etaCoordinateMeanPath_preserves_transverse (η s : ℝ) (x : Cell)
    (i j : Fin 3) (h : ¬ (i = 0 ∧ j = 0)) :
    ((etaTrigTensor η).coordinateMeanPath 2 s).field x i j = etaField η x i j := by
  let A := etaTrigTensor η
  have hmean : (A.coordinateMean 2).field x i j = etaField η x i j := by
    rw [A.coordinateMean_field,show A.field = etaField η from etaTrigTensor_field η]
    simp only [etaField_update_third η x _ i j h]
    simp
  change (A.coordinateMeanPath 2 s).field x i j = _
  rw [A.coordinateMeanPath_field_convex,hmean,show A.field = etaField η from etaTrigTensor_field η]
  ring

/-- The axial entry is exactly its third-coordinate mean plus the
specified multiple of the original oscillation. -/
theorem etaCoordinateMeanPath_axial (η s : ℝ) (x : Cell) :
    ((etaTrigTensor η).coordinateMeanPath 2 s).field x 0 0 =
      (1-s) * (∫ t : UnitAddCircle, Class49.alpha (Function.update x 2 t)) + s * Class49.alpha x := by
  rw [TrigTensor.coordinateMeanPath_field_convex,TrigTensor.coordinateMean_field,etaTrigTensor_field]
  simp [etaField]

/-- For every admissible fixed real moving amplitude, only countably
many scales of the original third-coordinate axial modes can be flat.
On every closed bounded energy window the exception set is finite. -/
theorem etaCoordinateMeanPath_exceptions (η : ℝ) (hη : |η| < 1) :
    {s ∈ Icc (0 : ℝ) 1 | ¬ NoFlatOn ((etaTrigTensor η).coordinateMeanPath 2 s).field univ}.Countable ∧
    ∀ M : ℝ, {s ∈ Icc (0 : ℝ) 1 |
      ∃ E ∈ Icc (0 : ℝ) M, Flat ((etaTrigTensor η).coordinateMeanPath 2 s).field E}.Finite := by
  have hA : RealElliptic (etaTrigTensor η).field (min (1/50) (1-|η|)) := by
    rw [etaTrigTensor_field]
    exact etaField_elliptic η
  have hpos : 0 < min (1/50 : ℝ) (1-|η|) := lt_min (by norm_num) (sub_pos.mpr hη)
  exact ⟨(etaTrigTensor η).coordinateMeanPath_flatParameters_countable 2 hpos hA,
    (etaTrigTensor η).coordinateMeanPath_flatParameters_finite 2 hpos hA⟩

/-- The all-energy tensors approach the fixed prescribed unmatched
tensor along the exact segment. -/
theorem etaCoordinateMeanPath_good_near_one (η ε : ℝ) (hη : |η| < 1) (hε : 0 < ε) :
    ∃ s ∈ Ioo (max 0 (1-ε)) (1 : ℝ),
      NoFlatOn ((etaTrigTensor η).coordinateMeanPath 2 s).field univ := by
  have hA : RealElliptic (etaTrigTensor η).field (min (1/50) (1-|η|)) := by
    rw [etaTrigTensor_field]
    exact etaField_elliptic η
  exact (etaTrigTensor η).coordinateMeanPath_noFlat_near_one 2
    (lt_min (by norm_num) (sub_pos.mpr hη)) hA hε

end PeriodicAcoustic.Inertia.R159
