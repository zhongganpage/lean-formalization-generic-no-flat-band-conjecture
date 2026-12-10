import PeriodicAcoustic.TrigTensor
import PeriodicAcoustic.WeakFibre

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace PeriodicAcoustic.TrigTensor

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private def entry (A : TrigTensor) (i j : Fin 3) : C(Cell, ℝ) :=
  ⟨fun x => A.field x i j, A.field_continuous i j⟩

/-- A single bound on every matrix entry follows from the finite number of
entries and continuity of each entry on the compact torus. -/
theorem boundedField (A : TrigTensor) : BoundedField A.field where
  measurable i j := (A.field_continuous i j).aestronglyMeasurable
  bound := by
    let b := fun i j => ‖entry A i j‖
    refine ⟨∑ i, ∑ j, b i j, fun i j => Filter.Eventually.of_forall fun x => ?_⟩
    calc
      |A.field x i j| ≤ b i j := (entry A i j).norm_coe_le_norm x
      _ ≤ ∑ l, b i l := Finset.single_le_sum (fun l _ => norm_nonneg (entry A i l))
        (Finset.mem_univ j)
      _ ≤ ∑ h, ∑ l, b h l := Finset.single_le_sum
        (fun h _ => Finset.sum_nonneg fun l _ => norm_nonneg (entry A h l))
        (Finset.mem_univ i)

/-- Physical unit-period lower window, directly applicable to a finite
Fourier array once a pointwise ellipticity floor is supplied. -/
theorem noFlatOn_low (A : TrigTensor) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A.field a) :
    NoFlatOn A.field (Set.Ico 0 (4 * Real.pi ^ 2 * a)) :=
  low_energy_noFlatOn A.field a ha A.boundedField hell

end PeriodicAcoustic.TrigTensor
