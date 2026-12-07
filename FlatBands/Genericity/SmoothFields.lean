import FlatBands.Genericity.CoefficientShifts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

open MeasureTheory Set UnitAddTorus
open scoped Topology ENNReal ComplexConjugate ContDiff
noncomputable section
local instance genericSmoothFieldsMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance genericSmoothFieldsProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace FlatBands.TorusFibre
open FourierTorus

abbrev Cover (n : ℕ) := Fin n → ℝ
abbrev Cell (n : ℕ) := ↥(Icc (0 : Cover n) 1)
def periodicLift {n : ℕ} (f : C(T n, ℂ)) (x : Cover n) : ℂ :=
  f (fun i => (x i : UnitAddCircle))

/-- Real symmetric periodic fields whose lifts to Euclidean space are of class C^m. -/
@[ext] structure SmoothField (n : ℕ) (m : WithTop ℕ∞) where
  entries : Fin n → Fin n → C(T n, ℂ)
  real_entries : ∀ i j x, conj (entries i j x) = entries i j x
  symm_entries : ∀ i j, entries i j = entries j i
  smooth_entries : ∀ i j, ContDiff ℝ m (periodicLift (entries i j))

namespace SmoothField
variable {n : ℕ} {m : WithTop ℕ∞}
abbrev Order (m : WithTop ℕ∞) := {q : ℕ // 0 < q ∧ (q : WithTop ℕ∞) ≤ m}

def jet (A : SmoothField n m) (i j : Fin n) (q : Order m) :
    C(Cell n, ContinuousMultilinearMap ℝ (fun _ : Fin q.val => Cover n) ℂ) where
  toFun x := iteratedFDeriv ℝ q.val (periodicLift (A.entries i j)) x.val
  continuous_toFun := ((A.smooth_entries i j).continuous_iteratedFDeriv q.property.2).comp
    continuous_subtype_val

/-- The C^m topology is uniform convergence of the coefficients and of each positive-order
derivative through order m on the compact unit cube. The product over all orders gives the
usual smooth topology when m is infinite. -/
def coordinates (A : SmoothField n m) :=
  (A.entries, fun (i j : Fin n) (q : Order m) => jet A i j q)

instance : TopologicalSpace (SmoothField n m) :=
  TopologicalSpace.induced coordinates inferInstance

theorem continuous_entries : Continuous (SmoothField.entries (n := n) (m := m)) :=
  (continuous_induced_dom (f := coordinates (n := n) (m := m))).fst

/-- A continuous entry represents an essentially bounded coefficient. -/
def field (A : SmoothField n m) : SymField n := by
  let incl := ContinuousMap.toLp (E := ℂ) ⊤ (volume : Measure (T n)) ℂ
  refine ⟨fun i j => incl (A.entries i j), ?_, ?_⟩
  · intro i j
    filter_upwards [ContinuousMap.coeFn_toLp (volume : Measure (T n)) (𝕜 := ℂ) (A.entries i j)
        (p := ⊤)] with x hx
    change conj (incl (A.entries i j) x) = incl (A.entries i j) x
    rw [show incl (A.entries i j) x = A.entries i j x from hx]
    exact A.real_entries i j x
  · intro i j
    exact congrArg incl (A.symm_entries i j)

theorem continuous_field : Continuous (field (n := n) (m := m)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (ContinuousMap.toLp (E := ℂ) ⊤ (volume : Measure (T n)) ℂ).continuous.comp <|
    (continuous_apply j).comp ((continuous_apply i).comp continuous_entries)

private def diagonal (s : ℝ) (i j : Fin n) : ℂ := if i = j then (s : ℂ) else 0

/-- The constant scalar identity perturbation, in the C^m space itself. -/
def shift (A : SmoothField n m) (s : ℝ) : SmoothField n m where
  entries i j := A.entries i j + ContinuousMap.const _ (diagonal s i j)
  real_entries i j x := by
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, map_add, A.real_entries]
    by_cases h : i = j <;> simp [diagonal, h]
  symm_entries i j := by
    by_cases h : i = j
    · subst j; rfl
    · simp [diagonal, h, Ne.symm h, A.symm_entries i j]
  smooth_entries i j := (A.smooth_entries i j).add contDiff_const

@[simp] theorem shift_zero (A : SmoothField n m) : A.shift 0 = A := by
  apply SmoothField.ext
  funext i j
  ext x
  by_cases h : i = j <;> simp [shift, diagonal, h]

theorem jet_shift (A : SmoothField n m) (s : ℝ) (i j : Fin n) (q : Order m) :
    jet (A.shift s) i j q = jet A i j q := by
  apply ContinuousMap.ext
  intro x
  change iteratedFDeriv ℝ q.val
    (periodicLift (A.entries i j) + fun _ : Cover n => diagonal s i j) x.val =
    iteratedFDeriv ℝ q.val (periodicLift (A.entries i j)) x.val
  rw [iteratedFDeriv_add ((A.smooth_entries i j).of_le q.property.2) contDiff_const,
    iteratedFDeriv_const_of_ne q.property.1.ne']
  simp

theorem continuous_shift (A : SmoothField n m) : Continuous A.shift := by
  apply continuous_induced_rng.mpr
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun s : ℝ => A.entries i j + ContinuousMap.const _ (diagonal s i j))
    apply Continuous.add continuous_const
    apply Continuous.comp ContinuousMap.continuous_const'
    by_cases h : i = j
    · simpa [diagonal, h] using Complex.continuous_ofReal
    · simp [diagonal, h, continuous_const]
  · have hz : (fun s : ℝ => (coordinates (A.shift s)).2) =
        (fun _ : ℝ => (coordinates A).2) := by
      funext s i j q
      exact jet_shift A s i j q
    exact hz ▸ continuous_const

theorem field_shift (A : SmoothField n m) (s : ℝ) :
    (A.shift s).field = shiftField A.field s := by
  apply Subtype.ext
  funext i j
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (volume : Measure (T n)) (𝕜 := ℂ) ((A.shift s).entries i j)
      (p := ⊤), ContinuousMap.coeFn_toLp (volume : Measure (T n)) (𝕜 := ℂ) (A.entries i j)
      (p := ⊤), shiftField_ae A.field s i j] with x hx hy hz
  change (ContinuousMap.toLp ⊤ volume ℂ ((A.shift s).entries i j)) x = _
  rw [hx, hz, show (A.field.1 i j) x = A.entries i j x from hy]
  rfl

end SmoothField
end FlatBands.TorusFibre
