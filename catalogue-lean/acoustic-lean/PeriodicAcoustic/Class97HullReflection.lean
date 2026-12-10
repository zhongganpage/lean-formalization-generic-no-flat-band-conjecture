import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Classification of integral reflections preserving the six oriented
edge vectors of the literal Class 97 Fourier support hull. -/

open Matrix
open scoped Matrix

namespace PeriodicAcoustic.Class97

abbrev HullVector := Fin 3 → ℤ
abbrev HullMatrix := Matrix (Fin 3) (Fin 3) ℤ

def hullEdgeU : HullVector := ![2, 1, 0]
def hullEdgeV : HullVector := ![0, 11, 0]
def hullEdgeW : HullVector := ![0, 0, 4]

/-- Full lattice lengths of the three unoriented hull edges are 1, 11, and 4. -/
def IsClass97HullEdge (v : HullVector) : Prop :=
  v = hullEdgeU ∨ v = -hullEdgeU ∨ v = hullEdgeV ∨ v = -hullEdgeV ∨ v = hullEdgeW ∨ v = -hullEdgeW

def class97HullLabelReflectU : HullMatrix := !![-1, 0, 0; -1, 1, 0; 0, 0, 1]
def class97HullLabelReflectV : HullMatrix := !![1, 0, 0; 1, -1, 0; 0, 0, 1]
def class97HullLabelReflectW : HullMatrix := !![1, 0, 0; 0, 1, 0; 0, 0, -1]

private def divisibleVector (d : ℤ) (v : HullVector) : Prop := ∀ i, d ∣ v i

private theorem divisibleVector_mapped (T : HullMatrix) (d : ℤ) (v : HullVector)
    (h : divisibleVector d v) : divisibleVector d (T *ᵥ v) := by
  choose w hw using h
  have hv : v = d • w := funext hw
  rw [hv, Matrix.mulVec_smul]
  exact fun i => ⟨(T *ᵥ w) i, rfl⟩

private theorem divisibleVector_mapped_iff (S T : HullMatrix) (hInv : S * T = 1)
    (d : ℤ) (v : HullVector) :
    divisibleVector d (T *ᵥ v) ↔ divisibleVector d v := by
  constructor
  · intro h
    have h' := divisibleVector_mapped S d (T *ᵥ v) h
    rw [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec] at h'
    exact h'
  · exact divisibleVector_mapped T d v

private theorem divisibleVector_neg_iff (d : ℤ) (v : HullVector) :
    divisibleVector d (-v) ↔ divisibleVector d v := by
  simp only [divisibleVector, Pi.neg_apply, dvd_neg]

private theorem div11_hullV : divisibleVector 11 hullEdgeV := by
  intro i
  fin_cases i <;> norm_num [hullEdgeV]

private theorem div4_hullW : divisibleVector 4 hullEdgeW := by
  intro i
  fin_cases i <;> norm_num [hullEdgeW]

private theorem not_div11_hullU : ¬ divisibleVector 11 hullEdgeU := by
  intro h
  have h' := h 0
  norm_num [hullEdgeU] at h'

private theorem not_div4_hullU : ¬ divisibleVector 4 hullEdgeU := by
  intro h
  have h' := h 0
  norm_num [hullEdgeU] at h'

private theorem not_div11_hullW : ¬ divisibleVector 11 hullEdgeW := by
  intro h
  have h' := h 2
  change (11 : ℤ) ∣ 4 at h'
  norm_num at h'

private theorem not_div4_hullV : ¬ divisibleVector 4 hullEdgeV := by
  intro h
  have h' := h 1
  norm_num [hullEdgeV] at h'

/-- A unimodular lattice map of the hull cannot permute the directions
because the full edge lengths have distinct divisibility. -/
theorem class97Hull_directions_preserved (S T : HullMatrix) (hInv : S * T = 1)
    (hEdge : ∀ v, IsClass97HullEdge v → IsClass97HullEdge (T *ᵥ v)) :
    (T *ᵥ hullEdgeU = hullEdgeU ∨ T *ᵥ hullEdgeU = -hullEdgeU) ∧
    (T *ᵥ hullEdgeV = hullEdgeV ∨ T *ᵥ hullEdgeV = -hullEdgeV) ∧
    (T *ᵥ hullEdgeW = hullEdgeW ∨ T *ᵥ hullEdgeW = -hullEdgeW) := by
  have hu₁₁ : ¬ divisibleVector 11 (T *ᵥ hullEdgeU) :=
    mt (divisibleVector_mapped_iff S T hInv 11 hullEdgeU).mp not_div11_hullU
  have hu₄ : ¬ divisibleVector 4 (T *ᵥ hullEdgeU) :=
    mt (divisibleVector_mapped_iff S T hInv 4 hullEdgeU).mp not_div4_hullU
  have hv₁₁ := divisibleVector_mapped T 11 hullEdgeV div11_hullV
  have hw₄ := divisibleVector_mapped T 4 hullEdgeW div4_hullW
  have hU := hEdge hullEdgeU (Or.inl rfl)
  have hV := hEdge hullEdgeV (Or.inr (Or.inr (Or.inl rfl)))
  have hW := hEdge hullEdgeW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  refine ⟨?_, ?_, ?_⟩
  · rcases hU with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hu₁₁ (h.symm ▸ div11_hullV)).elim
    · exact (hu₁₁ (h.symm ▸ (divisibleVector_neg_iff 11 hullEdgeV).2 div11_hullV)).elim
    · exact (hu₄ (h.symm ▸ div4_hullW)).elim
    · exact (hu₄ (h.symm ▸ (divisibleVector_neg_iff 4 hullEdgeW).2 div4_hullW)).elim
  · rcases hV with h | h | h | h | h | h
    · exact (not_div11_hullU (h ▸ hv₁₁)).elim
    · exact (not_div11_hullU ((divisibleVector_neg_iff 11 hullEdgeU).1 (h ▸ hv₁₁))).elim
    · exact Or.inl h
    · exact Or.inr h
    · exact (not_div11_hullW (h ▸ hv₁₁)).elim
    · exact (not_div11_hullW ((divisibleVector_neg_iff 11 hullEdgeW).1 (h ▸ hv₁₁))).elim
  · rcases hW with h | h | h | h | h | h
    · exact (not_div4_hullU (h ▸ hw₄)).elim
    · exact (not_div4_hullU ((divisibleVector_neg_iff 4 hullEdgeU).1 (h ▸ hw₄))).elim
    · exact (not_div4_hullV (h ▸ hw₄)).elim
    · exact (not_div4_hullV ((divisibleVector_neg_iff 4 hullEdgeV).1 (h ▸ hw₄))).elim
    · exact Or.inl h
    · exact Or.inr h

private theorem hull_preserving_matrix_entries (T : HullMatrix) (u v w : ℤ)
    (hu : T *ᵥ hullEdgeU = u • hullEdgeU)
    (hv : T *ᵥ hullEdgeV = v • hullEdgeV)
    (hw : T *ᵥ hullEdgeW = w • hullEdgeW) :
    T 0 0 = u ∧ T 0 1 = 0 ∧ T 0 2 = 0 ∧
    2 * T 1 0 = u - v ∧ T 1 1 = v ∧ T 1 2 = 0 ∧
    T 2 0 = 0 ∧ T 2 1 = 0 ∧ T 2 2 = w := by
  have hu₀ := congrFun hu 0
  have hu₁ := congrFun hu 1
  have hu₂ := congrFun hu 2
  have hv₀ := congrFun hv 0
  have hv₁ := congrFun hv 1
  have hv₂ := congrFun hv 2
  have hw₀ := congrFun hw 0
  have hw₁ := congrFun hw 1
  have hw₂ := congrFun hw 2
  simp [hullEdgeU, hullEdgeV, hullEdgeW, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at *
  omega

/-- Every proper hyperplane reflection preserving this hull reverses
exactly one of the three primitive directions. The determinant gives the
orientation and excluding −I excludes reversal of all three. -/
theorem class97Hull_reflection_candidates (S T : HullMatrix) (hInv : S * T = 1)
    (hEdge : ∀ v, IsClass97HullEdge v → IsClass97HullEdge (T *ᵥ v))
    (hDet : T.det = -1) (hNotInversion : T ≠ -1) :
    T = class97HullLabelReflectU ∨ T = class97HullLabelReflectV ∨ T = class97HullLabelReflectW := by
  obtain ⟨hU, hV, hW⟩ := class97Hull_directions_preserved S T hInv hEdge
  have signs (e : HullVector) (he : T *ᵥ e = e ∨ T *ᵥ e = -e) :
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ T *ᵥ e = s • e := by
    rcases he with h | h
    · exact ⟨1, Or.inl rfl, by simpa only [one_smul] using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa only [neg_smul, one_smul] using h⟩
  obtain ⟨u, hu, hu'⟩ := signs hullEdgeU hU
  obtain ⟨v, hv, hv'⟩ := signs hullEdgeV hV
  obtain ⟨w, hw, hw'⟩ := signs hullEdgeW hW
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ :=
    hull_preserving_matrix_entries T u v w hu' hv' hw'
  have hd : u * v * w = -1 := by
    simpa [Matrix.det_fin_three, h00, h01, h02, h11, h12, h20, h21, h22] using hDet
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    norm_num at hd
  · right
    right
    have h10' : T 1 0 = 0 := by omega
    ext i j
    fin_cases i <;> fin_cases j <;> simp [class97HullLabelReflectW, h00, h01, h02, h10', h11, h12, h20, h21, h22]
  · right
    left
    have h10' : T 1 0 = 1 := by omega
    ext i j
    fin_cases i <;> fin_cases j <;> simp [class97HullLabelReflectV, h00, h01, h02, h10', h11, h12, h20, h21, h22]
  · left
    have h10' : T 1 0 = -1 := by omega
    ext i j
    fin_cases i <;> fin_cases j <;> simp [class97HullLabelReflectU, h00, h01, h02, h10', h11, h12, h20, h21, h22]
  · exfalso
    apply hNotInversion
    have h10' : T 1 0 = 0 := by omega
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10', h11, h12, h20, h21, h22]

/-- A real affine lift with the spatial linear part dual to the indicated
lattice action on Fourier labels. -/
def class97HullSpatialLift (T : HullMatrix) (b x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Tᵀ.map (fun z : ℤ => (z : ℝ)) *ᵥ x + b

theorem class97HullSpatialLift_U (b x : Fin 3 → ℝ) :
    class97HullSpatialLift class97HullLabelReflectU b x =
      ![-x 0 - x 1 + b 0, x 1 + b 1, x 2 + b 2] := by
  ext i
  fin_cases i <;> simp [class97HullSpatialLift, class97HullLabelReflectU, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Pi.add_apply]
  ring

theorem class97HullSpatialLift_V (b x : Fin 3 → ℝ) :
    class97HullSpatialLift class97HullLabelReflectV b x =
      ![x 0 + x 1 + b 0, -x 1 + b 1, x 2 + b 2] := by
  ext i
  fin_cases i <;> simp [class97HullSpatialLift, class97HullLabelReflectV, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Pi.add_apply]

theorem class97HullSpatialLift_W (b x : Fin 3 → ℝ) :
    class97HullSpatialLift class97HullLabelReflectW b x =
      ![x 0 + b 0, x 1 + b 1, -x 2 + b 2] := by
  ext i
  fin_cases i <;> simp [class97HullSpatialLift, class97HullLabelReflectW, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Pi.add_apply]

/-- Existence of a fixed point removes the translations tangent to the
fixed hyperplane. The surviving shear in case V affects only the axial
translation of the slice. -/
theorem class97Hull_spatial_reflection_cases (S T : HullMatrix) (b : Fin 3 → ℝ)
    (hInv : S * T = 1) (hEdge : ∀ v, IsClass97HullEdge v → IsClass97HullEdge (T *ᵥ v))
    (hDet : T.det = -1) (hNotInversion : T ≠ -1)
    (hFixed : ∃ x, class97HullSpatialLift T b x = x) :
    (T = class97HullLabelReflectU ∧ ∀ x, class97HullSpatialLift T b x =
      ![-x 0 - x 1 + b 0, x 1, x 2]) ∨
    (T = class97HullLabelReflectV ∧ ∀ x, class97HullSpatialLift T b x =
      ![x 0 + x 1 + b 0, -x 1 + b 1, x 2]) ∨
    (T = class97HullLabelReflectW ∧ ∀ x, class97HullSpatialLift T b x =
      ![x 0, x 1, -x 2 + b 2]) := by
  obtain ⟨x₀, hx₀⟩ := hFixed
  rcases class97Hull_reflection_candidates S T hInv hEdge hDet hNotInversion with rfl | rfl | rfl
  · left
    refine ⟨rfl, fun x => ?_⟩
    have h₁ := congrFun hx₀ 1
    have h₂ := congrFun hx₀ 2
    rw [class97HullSpatialLift_U] at h₁ h₂
    change x₀ 1 + b 1 = x₀ 1 at h₁
    change x₀ 2 + b 2 = x₀ 2 at h₂
    have hb₁ : b 1 = 0 := by linarith
    have hb₂ : b 2 = 0 := by linarith
    rw [class97HullSpatialLift_U, hb₁, hb₂, add_zero, add_zero]
  · right
    left
    refine ⟨rfl, fun x => ?_⟩
    have h₂ := congrFun hx₀ 2
    rw [class97HullSpatialLift_V] at h₂
    change x₀ 2 + b 2 = x₀ 2 at h₂
    have hb₂ : b 2 = 0 := by linarith
    rw [class97HullSpatialLift_V, hb₂, add_zero]
  · right
    right
    refine ⟨rfl, fun x => ?_⟩
    have h₀ := congrFun hx₀ 0
    have h₁ := congrFun hx₀ 1
    rw [class97HullSpatialLift_W] at h₀ h₁
    change x₀ 0 + b 0 = x₀ 0 at h₀
    change x₀ 1 + b 1 = x₀ 1 at h₁
    have hb₀ : b 0 = 0 := by linarith
    have hb₁ : b 1 = 0 := by linarith
    rw [class97HullSpatialLift_W, hb₀, hb₁, add_zero, add_zero]

end PeriodicAcoustic.Class97
