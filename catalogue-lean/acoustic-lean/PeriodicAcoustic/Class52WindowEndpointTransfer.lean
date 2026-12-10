import PeriodicAcoustic.Class52WindowFiniteData
import PeriodicAcoustic.Class52InertiaTail
import PeriodicAcoustic.Class52PositiveLower

/-! The literal table inherits the finite inertia comparison on each
normalized closed interval. -/

noncomputable section

open UnitAddTorus Set
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class52

open Class49

/-- The physical zero-mean absence conclusion for one specified phase. -/
def MeanZeroAbsent (k : Phase) (E : ℝ) : Prop :=
  ¬ ∃ f : FormVector k, f.val ≠ 0 ∧ ZeroAxialMean f.val ∧
    ∀ v, weakForm tensor.field v f = (E : ℂ)*inner ℂ v.val f.val

private theorem WindowRow.lowerEigenvalues_pos_of_zeroCount (r : WindowRow)
    (h : r.EndpointInertia) (hz : r.negativeCount = 0) :
    ∀ j, 0 < r.lowerMatrix_isHermitian.eigenvalues j := by
  classical
  intro j
  refine lt_of_le_of_ne ?_ (h.2.2.2 j).symm
  by_contra hn
  have hNeg : r.lowerMatrix_isHermitian.eigenvalues j < 0 := lt_of_not_ge hn
  have hPos : 0 < r.lowerNegativeCount :=
    (Set.ncard_pos (s := {i | r.lowerMatrix_isHermitian.eigenvalues i < 0})).mpr ⟨j, hNeg⟩
  rw [h.2.1, hz] at hPos
  exact (lt_irrefl _ hPos)

/-- On a row with zero count, the lower matrix alone covers all energies
down to zero. Every other row uses the exact matching endpoint counts. -/
theorem windowRow_meanZeroAbsent_of_endpointInertia (i : Fin 14)
    (hInertia : (windowRow i).EndpointInertia) {e : ℝ}
    (he : e ∈ (windowRow i).certifiedInterval) :
    MeanZeroAbsent (windowRow i).phase (Real.pi^2*e) := by
  let r := windowRow i
  have hCover (n : Index) (hn : n 0 ≠ 0)
      (h : physicalStencilDiagonal r.gamma1 r.gamma2 n ≤ (r.upper : ℝ)) :
      n ∈ r.indices := windowRow_indices_complete i n hn h
  have hRetain (j : Fin 5) (n : Index) (hn : n ∈ r.lowerOutputs j) :
      retainStencilOutput (squareStencil j) r.indices n := ((r.mem_lowerOutputs_iff j n).mp hn).2
  by_cases hZero : r.negativeCount = 0
  · exact not_exists_meanZero_weakFibre_of_positive_lower r.phase r.gamma1 r.gamma2 r.upper e
      r.phase_axial r.phase_first r.phase_second he.2 r.indices hCover r.lowerOutputs hRetain
      (r.lowerEigenvalues_pos_of_zeroCount hInertia hZero)
  · have hLo : r.certifiedLower = r.lower := ite_eq_right hZero
    have he' : e ∈ Icc (r.lower : ℝ) (r.upper : ℝ) := by
      rw [← hLo]
      exact he
    exact not_exists_meanZero_weakFibre_of_endpoint_inertia r.phase r.gamma1 r.gamma2
      r.lower r.upper e r.phase_axial r.phase_first r.phase_second he' r.indices
      (fun n hn => r.indices_nonzero_axial hn) hCover r.lowerOutputs hRetain
      hInertia.matching_counts hInertia.2.2.2

/-- Matching literal endpoint inertia in all rows implies the Class 52
window once axial-zero-plane absence has been transferred to a full fibre. -/
theorem noFlatOn_Class52_of_endpointInertia
    (hRows : ∀ i : Fin 14, (windowRow i).EndpointInertia)
    (hTransfer : ∀ (k : Phase) (E : ℝ), k 0 = 0 → MeanZeroAbsent k E →
      ∃ k' : Phase, ¬ Present tensor.field k' E) :
    NoFlatOn tensor.field (Icc 0 ((149/10 : ℝ)*Real.pi^2)) := by
  apply noFlatOn_Class52_of_windowRows
  intro i e he
  exact hTransfer (windowRow i).phase (Real.pi^2*e) (windowRow i).phase_axial
    (windowRow_meanZeroAbsent_of_endpointInertia i (hRows i) he)

end PeriodicAcoustic.Class52
