import PeriodicAcoustic.FiniteArrayNoFlat
import PeriodicAcoustic.FiniteFourierArrays
import PeriodicAcoustic.PointwiseArrayEllipticity

/-! All-energy genericity on an explicitly realized finite Fourier space
with a prescribed positive definite mean. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace PeriodicAcoustic.FourierArrayFamily
variable {ι : Type*} [Fintype ι]

/-- The physical positivity condition is tested at every spatial point
and every nonzero real test vector. -/
def admissible (F : FourierArrayFamily ι) : Set (ι → ℝ) :=
  {v | positiveField (F.tensor v).field}

theorem zero_mem_admissible (F : FourierArrayFamily ι)
    (hmean : ∀ w : Phase, w ≠ 0 → 0 < ∑ i,∑ j,F.background i j*(w i*w j)) :
    (0:ι→ℝ) ∈ F.admissible := by
  change positiveField (F.tensor 0).field
  rw [F.tensor_field]
  intro x w hw
  simpa [coefficientField,coefficientDirection] using hmean w hw

theorem admissible_open (F : FourierArrayFamily ι) : IsOpen F.admissible := by
  have h : F.admissible = {v : ι → ℝ | ∃ a>0, RealElliptic (F.tensor v).field a} := by
    ext v; exact positiveField_iff_uniform (F.tensor v).field_continuous
  rw [h]; exact F.admissible_isOpen

/-- At a fixed finite set of nonzero frequencies and a fixed positive
definite mean, the exceptional arrays are Lebesgue null and the good
arrays form a dense Gδ in the full open region of positive tensors.
The mean identity holds also at inadmissible arrays. -/
theorem generic_noFlat (F : FourierArrayFamily ι)
    (hmean : ∀ w : Phase, w ≠ 0 → 0 < ∑ i,∑ j,F.background i j*(w i*w j)) :
    (∀ (v : ι→ℝ) i j, (F.tensor v).meanMatrix i j = F.background i j) ∧
      volume {v ∈ F.admissible | ¬ NoFlatOn (F.tensor v).field univ} = 0 ∧
      IsGδ {v : F.admissible | NoFlatOn (F.tensor v.1).field univ} ∧
      Dense {v : F.admissible | NoFlatOn (F.tensor v.1).field univ} := by
  refine ⟨F.tensor_meanMatrix,?_⟩
  let C := (constantTensor F.background F.backgroundSymmetric).field
  let B := fun l => (F.basisTensor l).field
  have hc : C = (fun _ => F.background) := by
    funext x i j; exact constantTensor_field _ _ _ _ _
  have hCpos : positiveField C := by
    rw [hc]; exact fun _ w hw => hmean w hw
  obtain ⟨a,ha,hCa⟩ := (positiveField_iff_uniform (A:=C) (by rw [hc]; exact fun _ _ => continuous_const)).mp hCpos
  have hA : coefficientField C B = fun v => (F.tensor v).field := by
    funext v; rw [F.tensor_field,hc]
  have hU : admissibleCoefficientSet C B = F.admissible := by
    ext v
    change (∃ a>0, RealElliptic (coefficientField C B v) a) ↔ positiveField (F.tensor v).field
    rw [hA]
    exact (positiveField_iff_uniform (F.tensor v).field_continuous).symm
  have h := finiteCoefficientArrays_generic_noFlat F.background F.backgroundSymmetric ha hCa B
    (fun l => (F.basisTensor l).field_continuous) (fun l => (F.basisTensor l).field_symmetric)
  change volume {v ∈ admissibleCoefficientSet C B | ¬ NoFlatOn (coefficientField C B v) univ} = 0 ∧
    IsGδ {v : admissibleCoefficientSet C B | NoFlatOn (coefficientField C B v.1) univ} ∧
    Dense {v : admissibleCoefficientSet C B | NoFlatOn (coefficientField C B v.1) univ} at h
  let P (U : Set (ι→ℝ)) : Prop :=
    volume {v ∈ U | ¬ NoFlatOn (F.tensor v).field univ} = 0 ∧
    IsGδ {v : U | NoFlatOn (F.tensor v.1).field univ} ∧
    Dense {v : U | NoFlatOn (F.tensor v.1).field univ}
  have hP : P (admissibleCoefficientSet C B) := by simpa only [P,hA] using h
  exact (congrArg P hU).mp hP

end PeriodicAcoustic.FourierArrayFamily
