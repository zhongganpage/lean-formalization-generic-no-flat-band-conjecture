import PeriodicAcoustic.Class65HorizontalKernel
import PeriodicAcoustic.Class65DetuningRounding

/-! The grouped axial-vertical horizontal Fourier force majorant for
the actual Class 65 complex kernel. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class59 (AxialHop axialHopLabel axialHopLabel_axial_le)
open Class62 (axialHopLabel_vertical_le axialVerticalCoefficientMilli
  axialVerticalCoefficientMilli_eq_sum_norm)
open Class49.AnalyticStrip (Horizontal)

def groupedHorizontalForce (p : DetuningRegime) (f : CellL2) (n r lag v : ℤ) : Horizontal :=
  ∑ a : AxialHop, if axialHopLabel a 0 = lag ∧ axialHopLabel a 2 = v
    then p.horizontalHop f n r a else 0

theorem groupedHorizontalForce_norm_le (p : DetuningRegime) (f : CellL2) (n r lag v : ℤ) :
    ‖p.groupedHorizontalForce f n r lag v‖ ≤
      (p.forceMillion n (n-lag) v : ℝ)/1000000 * ‖horizontalFourierRow f (n-lag) (r-v)‖ := by
  let P := Real.sqrt ((((n : ℝ)+1/2)^2+(p.theta : ℝ)^2) *
    ((((n-lag : ℤ) : ℝ)+1/2)^2+(p.theta : ℝ)^2))
  let U := ‖horizontalFourierRow f (n-lag) (r-v)‖
  have h (a : AxialHop) : ‖if axialHopLabel a 0 = lag ∧ axialHopLabel a 2 = v
      then p.horizontalHop f n r a else 0‖ =
        (if axialHopLabel a 0 = lag ∧ axialHopLabel a 2 = v
          then ‖Class49.tensor.coefficient (axialHopLabel a) 0 0‖ else 0)*P*U := by
    by_cases ha : axialHopLabel a 0 = lag ∧ axialHopLabel a 2 = v
    · rw [ite_eq_left ha, ite_eq_left ha]
      simp only [horizontalHop, norm_smul, horizontalShift_norm, axialHopScalar,
        norm_mul, ha.1, ha.2, ← p.axialMomentum_toComplex, p.norm_axialMomentum]
      unfold P U
      rw [Real.sqrt_mul (by positivity)]
      ring
    · simp [ha]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [h]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← axialVerticalCoefficientMilli_eq_sum_norm]
  have hGrid := p.forceMillion_dominates n (n-lag) v
  rw [sub_sub_cancel] at hGrid
  exact mul_le_mul_of_nonneg_right hGrid (norm_nonneg _)

/-- Every physical hop belongs to one exact axial and vertical displacement
group. No horizontal group is discarded before the norm estimate. -/
theorem horizontalForce_eq_sum_groups (p : DetuningRegime) (f : CellL2) (n r : ℤ) :
    p.horizontalForce f n r =
      ∑ l : Fin 5, ∑ q : Fin 3, p.groupedHorizontalForce f n r ((l.val : ℤ)-2) ((q.val : ℤ)-1) := by
  unfold horizontalForce groupedHorizontalForce
  let T (i : Fin 5 × Fin 3) (a : AxialHop) : Horizontal :=
    if axialHopLabel a 0 = (i.1.val : ℤ)-2 ∧ axialHopLabel a 2 = (i.2.val : ℤ)-1
      then p.horizontalHop f n r a else 0
  change (∑ a, p.horizontalHop f n r a) =
    ∑ l : Fin 5, ∑ q : Fin 3, ∑ a, T (l,q) a
  rw [← Fintype.sum_prod_type (fun i : Fin 5 × Fin 3 => ∑ a, T i a), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hl := axialHopLabel_axial_le a
  have hq := axialHopLabel_vertical_le a
  let l : Fin 5 := ⟨(axialHopLabel a 0+2).toNat, by omega⟩
  let q : Fin 3 := ⟨(axialHopLabel a 2+1).toNat, by omega⟩
  have hlEq : (l.val : ℤ)-2 = axialHopLabel a 0 := by dsimp [l]; omega
  have hqEq : (q.val : ℤ)-1 = axialHopLabel a 2 := by dsimp [q]; omega
  symm
  rw [Finset.sum_eq_single (l,q)]
  · simp [T, hlEq, hqEq]
  · rintro ⟨a₀,a₂⟩ _ hn
    apply ite_eq_right
    intro h
    change axialHopLabel a 0 = (a₀.val : ℤ)-2 ∧
      axialHopLabel a 2 = (a₂.val : ℤ)-1 at h
    apply hn
    apply Prod.ext
    · apply Fin.ext
      change a₀.val = l.val
      omega
    · apply Fin.ext
      change a₂.val = q.val
      omega
  · simp

def horizontalForceGridBound (p : DetuningRegime) (f : CellL2) (n r : ℤ) : ℝ :=
  ∑ l : Fin 5, ∑ q : Fin 3,
    let a := (l.val : ℤ)-2
    let v := (q.val : ℤ)-1
    (p.forceMillion n (n-a) v : ℝ)/1000000 * ‖horizontalFourierRow f (n-a) (r-v)‖

theorem horizontalForce_norm_le_gridBound (p : DetuningRegime) (f : CellL2) (n r : ℤ) :
    ‖p.horizontalForce f n r‖ ≤ p.horizontalForceGridBound f n r := by
  rw [p.horizontalForce_eq_sum_groups]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro l _
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun q _ => p.groupedHorizontalForce_norm_le f n r _ _

/-- The physical normalized kernel satisfies the source low-strip row
inequality with exactly the rounded force used in the finite verification. -/
theorem horizontalFourierRow_norm_le_gridBound_div_gap (p : DetuningRegime) {e β : ℝ}
    (hβ : Class62.HorizontalSquaresAvoid e p.lowerOffset p.upperMargin β)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0)
    (n r : ℤ) (hr : r.natAbs ≤ p.strip) :
    ‖horizontalFourierRow (formGraphValue 0 u) n r‖ ≤
      p.horizontalForceGridBound (formGraphValue 0 u) n r/(p.verticalGap r : ℝ) := by
  have hp : 0 < (p.verticalGap r : ℝ) := by exact_mod_cast p.verticalGap_pos hr
  apply (le_div_iff₀ hp).mpr
  rw [mul_comm]
  exact (p.horizontalGap_mul_norm_le_force hβ u hu n r hr).trans
    (p.horizontalForce_norm_le_gridBound _ n r)

end PeriodicAcoustic.Class65.DetuningRegime
