import PeriodicAcoustic.Class62HorizontalMass
import PeriodicAcoustic.Class65PhysicalTraceLower
import PeriodicAcoustic.Class65PositiveExterior

/-! The physical Class 65 trace is exactly the weighted horizontal row
mass. A strict error ratio against this trace suffices for injectivity. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class59 Class62

theorem physicalTraceDiagonal_eq_horizontal (p : DetuningRegime) (f : CellL2) :
    p.physicalTraceDiagonal f =
      ∑ s : Bool, ∑ n : Fin 5, p.diagonal n*
        ∑' r : ℤ, ‖horizontalFourierRow f (outerLabel s n.val) r‖^2 := by
  simp only [physicalTraceDiagonal, axialL2Projection_norm_sq_eq_horizontal]

theorem physicalTraceDiagonal_nonneg (p : DetuningRegime) (f : CellL2) :
    0 ≤ p.physicalTraceDiagonal f := by
  unfold physicalTraceDiagonal
  exact Finset.sum_nonneg (fun s _ => Finset.sum_nonneg (fun n _ =>
    mul_nonneg (p.diagonal_pos n).le (sq_nonneg _)))

theorem trackedRows_zero_of_traceDiagonal_zero (p : DetuningRegime) (f : CellL2)
    (h : p.physicalTraceDiagonal f = 0) (n : ℤ) (hn : -5 ≤ n) (hn' : n ≤ 4) :
    axialL2Projection n f = 0 := by
  let E (s : Bool) (j : Fin 5) := p.diagonal j*‖axialL2Projection (outerLabel s j.val) f‖^2
  have hE (s : Bool) (j : Fin 5) : 0 ≤ E s j := mul_nonneg (p.diagonal_pos j).le (sq_nonneg _)
  change (∑ s : Bool, ∑ j : Fin 5, E s j) = 0 at h
  have hSide (s : Bool) : (∑ j : Fin 5, E s j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => Finset.sum_nonneg (fun j _ => hE s j))).mp h s
      (Finset.mem_univ _)
  have hRow (s : Bool) (j : Fin 5) : E s j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hE s j)).mp (hSide s) j (Finset.mem_univ _)
  have hproj (s : Bool) (j : Fin 5) : axialL2Projection (outerLabel s j.val) f = 0 := by
    have he := hRow s j
    change p.diagonal j*‖axialL2Projection (outerLabel s j.val) f‖^2 = 0 at he
    have hsq := (mul_eq_zero.mp he).resolve_left (p.diagonal_pos j).ne'
    exact norm_eq_zero.mp (by nlinarith only [hsq])
  by_cases hsign : 0 ≤ n
  · let j : Fin 5 := ⟨n.toNat, by omega⟩
    have hj : (j.val : ℤ) = n := by dsimp [j]; omega
    simpa [outerLabel, hj] using hproj false j
  · let j : Fin 5 := ⟨(-1-n).toNat, by omega⟩
    have hj : -1-(j.val : ℤ) = n := by dsimp [j]; omega
    simpa [outerLabel, hj] using hproj true j

/-- Once the two literal removed crossings are dominated by a strict
fraction of the trace, the physical kernel vanishes. -/
theorem kernel_eq_zero_of_removedCenter_ratio (p : DetuningRegime) (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (hu : p.normalizedPencil e β u = 0) {ρ : ℝ} (hρ : ρ < 1)
    (hError : -p.physicalRemovedCenter u ≤ ρ*p.physicalTraceDiagonal (formGraphValue 0 u)) :
    u = 0 := by
  have hTrace := p.physicalTraceDiagonal_add_removedCenter_le_zero_of_kernel e β u hu
  have hNonneg := p.physicalTraceDiagonal_nonneg (formGraphValue 0 u)
  have hScale : (1-ρ)*p.physicalTraceDiagonal (formGraphValue 0 u) ≤ 0 := by
    linarith only [hTrace,hError]
  have hZero : p.physicalTraceDiagonal (formGraphValue 0 u) = 0 := by
    apply le_antisymm _ hNonneg
    exact le_of_not_gt (fun ht => (not_lt_of_ge hScale) (mul_pos (sub_pos.mpr hρ) ht))
  exact p.kernel_eq_zero_of_trackedRows_zero e β u hu
    (p.trackedRows_zero_of_traceDiagonal_zero (formGraphValue 0 u) hZero)

end PeriodicAcoustic.Class65.DetuningRegime
