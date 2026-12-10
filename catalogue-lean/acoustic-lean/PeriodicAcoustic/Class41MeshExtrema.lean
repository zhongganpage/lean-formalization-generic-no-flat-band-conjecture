import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Choosing the actual cellwise extrema of a Lipschitz potential
provides the comparison constants for the periodic count. -/

open scoped NNReal

namespace PeriodicAcoustic.Class41

/-- On a partition of the unit interval into (J) equal cells, each
cell's exact lower and upper values have difference at most (B/J).
The statement includes both cell endpoints. -/
theorem exists_mesh_extrema_of_lipschitz (V : ℝ → ℝ) {B : ℝ≥0}
    (hV : LipschitzWith B V) {J : ℕ} (hJ : 0 < J) :
    ∃ vmin vmax : Fin J → ℝ,
      (∀ i, vmin i ≤ vmax i) ∧
      (∀ i, vmax i-vmin i ≤ (B:ℝ)/(J:ℝ)) ∧
      ∀ (i : Fin J) (x : ℝ),
        x ∈ Set.Icc ((i.val:ℝ)/(J:ℝ)) (((i.val:ℝ)+1)/(J:ℝ)) →
          vmin i ≤ V x ∧ V x ≤ vmax i := by
  let left (i : Fin J) : ℝ := (i.val:ℝ)/(J:ℝ)
  let right (i : Fin J) : ℝ := ((i.val:ℝ)+1)/(J:ℝ)
  let C (i : Fin J) := Set.Icc (left i) (right i)
  have hJpos : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hCells (i : Fin J) : (C i).Nonempty :=
    Set.nonempty_Icc.mpr (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hJpos.le)
  have hMin (i : Fin J) : ∃ a ∈ C i, IsMinOn V (C i) a :=
    isCompact_Icc.exists_isMinOn (hCells i) hV.continuous.continuousOn
  have hMax (i : Fin J) : ∃ b ∈ C i, IsMaxOn V (C i) b :=
    isCompact_Icc.exists_isMaxOn (hCells i) hV.continuous.continuousOn
  choose a ha hmin using hMin
  choose b hb hmax using hMax
  have hab (i : Fin J) : V (a i) ≤ V (b i) := hmin i (hb i)
  refine ⟨fun i => V (a i),fun i => V (b i),hab,?_,fun i x hx => ⟨hmin i hx,hmax i hx⟩⟩
  intro i
  have hlen : right i-left i = 1/(J:ℝ) := by
    dsimp only [right,left]
    rw [← sub_div]
    congr 1
    ring
  have hdist : dist (b i) (a i) ≤ right i-left i := by
    rw [Real.dist_eq,abs_le]
    have ha' : left i ≤ a i ∧ a i ≤ right i := ha i
    have hb' : left i ≤ b i ∧ b i ≤ right i := hb i
    constructor <;> linarith only [ha'.1,ha'.2,hb'.1,hb'.2]
  have hv := hV.dist_le_mul (b i) (a i)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hab i))] at hv
  refine hv.trans ((mul_le_mul_of_nonneg_left hdist B.coe_nonneg).trans ?_)
  rw [hlen,mul_one_div]

end PeriodicAcoustic.Class41
