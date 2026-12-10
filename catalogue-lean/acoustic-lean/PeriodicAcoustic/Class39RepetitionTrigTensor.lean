import PeriodicAcoustic.Class39RepetitionFiniteFourier
import PeriodicAcoustic.Class37IndependentOpticalCharts

/-! Convert the finite character expansions of the repeated physical
entries into the project's native real symmetric `TrigTensor` data. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class39

open Class37 Class43

/-- A real symmetric field with entrywise finite character expansions
admits one common, entry-symmetric finite Fourier tensor representation. -/
theorem exists_trigTensor_of_finiteCharacterExpansion (A : Field)
    (hSym : ∀ x i j, A x i j = A x j i)
    (hA : ∀ i j, HasFiniteCharacterExpansion (fun x => (A x i j : ℂ))) :
    ∃ T : TrigTensor, T.field = A := by
  classical
  choose S a hsum using hA
  let U : Finset Index := (Finset.univ : Finset (Fin 3 × Fin 3)).biUnion (fun p => S p.1 p.2)
  let coeff (i j : Fin 3) (n : Index) := if n ∈ S i j then a i j n else 0
  have hU (i j : Fin 3) : S i j ⊆ U := by
    intro n hn
    exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,hn⟩
  have hfull (i j : Fin 3) (x : Cell) : (∑ n ∈ U, coeff i j n * mFourier n x) = (A x i j : ℂ) := by
    have h : (A x i j : ℂ) = ∑ n ∈ S i j, a i j n * mFourier n x := hsum i j x
    rw [h]
    rw [← Finset.sum_subset (hU i j) (fun n _ hn => by simp [coeff,hn])]
    exact Finset.sum_congr rfl fun n hn => by simp [coeff,hn]
  let T : TrigTensor :=
    { frequencies := U
      background := 0
      amplitude := fun n i j => (coeff i j n + coeff j i n) / 4
      background_symm := fun _ _ => rfl
      amplitude_symm := fun n _ i j => by rw [add_comm (coeff i j n)] }
  refine ⟨T,?_⟩
  funext x i j
  have hterm (n : Index) :
      2 * (((coeff i j n + coeff j i n) / 4) * mFourier n x).re =
        ((coeff i j n * mFourier n x + coeff j i n * mFourier n x).re) / 2 := by
    rw [show (((coeff i j n+coeff j i n) / 4) * mFourier n x) =
      (coeff i j n * mFourier n x + coeff j i n * mFourier n x) / ((4 : ℝ) : ℂ) by push_cast; ring,
      Complex.div_ofReal_re]
    ring
  change 0 + (∑ n ∈ U, 2 * (((coeff i j n+coeff j i n) / 4) * mFourier n x).re) = _
  simp_rw [zero_add,hterm,Complex.add_re,← Finset.sum_div,Finset.sum_add_distrib,← Complex.re_sum,
    hfull,Complex.ofReal_re,hSym x j i]
  ring

/-- The independent positive transverse example is represented by actual
finite Fourier tensors in the original physical coordinates. Finite
repetition changes only the labels in the axial entry. -/
theorem exists_trigTensor_independentRepetition (α : Cell → ℝ)
    (a : Fin 2 → UnitAddCircle → ℝ)
    (hα : HasFiniteCharacterExpansion (fun x => (α x : ℂ)))
    (ha : ∀ i, HasFiniteCharacterExpansion (fun x : UnitAddTorus (Fin 1) => (a i (x 0) : ℂ)))
    {r : ℕ} (hr : 0 < r) : ∃ T : TrigTensor,
      T.field = stationaryField (α ∘ transverseCoverCell r) (independentTransverseConductivity a) 0 := by
  apply exists_trigTensor_of_finiteCharacterExpansion
  · apply stationaryField_symmetric
    intro y i j
    by_cases h : i = j <;> simp [independentTransverseConductivity,h,eq_comm]
  · intro i j
    unfold independentTransverseConductivity
    simpa only [one_mul] using finiteCharacterExpansion_independentRepetition α a 1 hα ha hr i j

end PeriodicAcoustic.Class39
