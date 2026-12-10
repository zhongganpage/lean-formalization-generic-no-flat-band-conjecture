import PeriodicAcoustic.ObliqueThomas

/-! Coefficient-only criterion for a transverse tensor with constant
obliquity. The comparison weight is constructed from the input tensor. -/

noncomputable section
open MeasureTheory UnitAddTorus Filter
open scoped BigOperators
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

/-- The scalar matrix whose diagonal is the axial component of A d. -/
def obliqueWeightField (A : Field) (d : Phase) : Field :=
  fun x i j => if i=j then ∑ l, d l*A x 0 l else 0

theorem obliqueWeightField_bounded (A : Field) (hA : BoundedField A) (d : Phase) :
    BoundedField (obliqueWeightField A d) := by
  obtain ⟨M,hM⟩ := hA.bound
  constructor
  · intro i j
    by_cases h : i=j
    · simp only [obliqueWeightField,h,ite_true,Fin.sum_univ_three]
      exact ((aestronglyMeasurable_const.mul (hA.measurable 0 0)).add
        (aestronglyMeasurable_const.mul (hA.measurable 0 1))).add
        (aestronglyMeasurable_const.mul (hA.measurable 0 2))
    · simp only [obliqueWeightField,h,ite_false]; exact aestronglyMeasurable_const
  · refine ⟨(∑ l, |d l|)*|M|,fun i j => ?_⟩
    have hall := ae_all_iff.mpr (fun j => hM 0 j)
    filter_upwards [hall] with x hx
    by_cases h : i=j
    · simp only [obliqueWeightField,h,ite_true,Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hx l).trans (le_abs_self M)) (abs_nonneg _)
    · simp only [obliqueWeightField,h,ite_false,abs_zero]
      positivity

theorem AxialOblique.of_mixed (A : Field) (d : Phase) (hn : d 0 = 1) (hi : AxiallyInvariant A)
    (hm : ∀ x i, i ≠ 0 → ∑ j, d j*A x i j = 0) : AxialOblique A (obliqueWeightField A d) d := by
  refine ⟨hi,hn,fun x i => ?_⟩
  by_cases h : i=0
  · subst i; simp [obliqueWeightField]
  · simpa only [h,ite_false] using hm x i h

theorem AxialOblique.weight_lower {A B : Field} {d : Phase} (hp : AxialOblique A B d)
    (a : ℝ) (ha : 0 ≤ a) (hell : RealElliptic A a) (x : Cell) : a ≤ B x 0 0 := by
  have he : ∑ i,∑ j, A x i j*(d i*d j) = B x 0 0 := calc
    _ = ∑ i, d i*(∑ j, d j*A x i j) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    _ = _ := by simp [hp.column,hp.normalized]
  have hn : 1 ≤ ∑ i, d i^2 := by
    rw [Fin.sum_univ_three,hp.normalized]
    nlinarith only [sq_nonneg (d 1),sq_nonneg (d 2)]
  have bound := hell x d
  rw [he] at bound
  exact (show a ≤ a * ∑ i, d i^2 by simpa using mul_le_mul_of_nonneg_left hn ha).trans bound

/-- If all transverse components of A d vanish for a fixed covector
with d₁=1, no energy is present throughout a nonempty open set of phases,
even after adding an arbitrary bounded, phase-independent L² operator. -/
theorem obliqueMetric_omitted_in_open (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (d : Phase) (hn : d 0 = 1) (hi : AxiallyInvariant A)
    (hm : ∀ x i, i ≠ 0 → ∑ j, d j*A x i j = 0) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ PresentWithPotential A W k E := by
  let hp := AxialOblique.of_mixed A d hn hi hm
  exact axialOblique_omitted_in_open A _ hA (obliqueWeightField_bounded A hA d) d hs a a ha hp
    (Eventually.of_forall (hp.weight_lower a ha.le hell)) ha hell W E U ho hne

end PeriodicAcoustic
