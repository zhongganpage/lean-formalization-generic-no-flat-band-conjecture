import PeriodicAcoustic.Class54IndexGeometry

/-! Exact Fourier seeds and dominant padding through the Class 61 window. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class61

open Class49 Class52

set_option maxRecDepth 2800

def seedBox : Finset Index :=
  ((Finset.range 39).product ((Finset.range 7).product (Finset.range 7))).image
    (fun p => g ((p.1 : ℤ)-19) ((p.2.1 : ℤ)-3) ((p.2.2 : ℤ)-3))

private theorem transverse_bounds (m : ℤ) (γ : ℝ) (hγ : 0 ≤ γ ∧ γ ≤ 1)
    (ht : (2*(m : ℝ)+γ)^2 ≤ 30) : -3 ≤ m ∧ m ≤ 3 := by
  have h : |2*(m : ℝ)+γ| < 6 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 6)).mp
    rw [sq_abs]
    linarith
  have hl : (-4 : ℝ) < (m : ℝ) := by linarith only [(abs_lt.mp h).1,hγ.2]
  have hu : (m : ℝ) < 4 := by linarith only [(abs_lt.mp h).2,hγ.1]
  have hl' : (-4 : ℤ) < m := by exact_mod_cast hl
  have hu' : m < 4 := by exact_mod_cast hu
  omega

private theorem mem_seedBox_of_diagonal_le (γ₁ γ₂ U : ℝ) (r : Index)
    (h₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (h₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1) (hU : U ≤ 30)
    (hd : physicalStencilDiagonal γ₁ γ₂ r ≤ U) : r ∈ seedBox := by
  have hx := sq_nonneg (2*(r 1 : ℝ)+γ₁)
  have hy := sq_nonneg (2*(r 2 : ℝ)+γ₂)
  have ha := sq_nonneg (r 0 : ℝ)
  dsimp only [physicalStencilDiagonal] at hd
  have ht : |(r 0 : ℝ)| < 20 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 20)).mp
    rw [sq_abs]
    linarith only [hd,hU,hx,hy]
  have hl : (-20 : ℤ) < r 0 := by exact_mod_cast (abs_lt.mp ht).1
  have hu : r 0 < 20 := by exact_mod_cast (abs_lt.mp ht).2
  have h0 : -19 ≤ r 0 ∧ r 0 ≤ 19 := by omega
  have h1 := transverse_bounds (r 1) γ₁ h₁ (by linarith only [hd,hU,ha,hy])
  have h2 := transverse_bounds (r 2) γ₂ h₂ (by linarith only [hd,hU,ha,hx])
  let a := (r 0+19).toNat
  let b := (r 1+3).toNat
  let c := (r 2+3).toNat
  have ha' : (a : ℤ) = r 0+19 := Int.toNat_of_nonneg (by omega)
  have hb' : (b : ℤ) = r 1+3 := Int.toNat_of_nonneg (by omega)
  have hc' : (c : ℤ) = r 2+3 := Int.toNat_of_nonneg (by omega)
  apply Finset.mem_image.mpr
  refine ⟨(a,b,c),?_,?_⟩
  · have hla : a < 39 := by omega
    have hlb : b < 7 := by omega
    have hlc : c < 7 := by omega
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hla,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlb,Finset.mem_range.mpr hlc⟩⟩
  · change g ((a : ℤ)-19) ((b : ℤ)-3) ((c : ℤ)-3) = r
    rw [ha',hb',hc',add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right]
    funext j
    fin_cases j <;> rfl

/-- The literal seed of nonzero axial labels with diagonal at most the upper endpoint. -/
def diagonalSeed (γ₁ γ₂ U : ℚ) : Finset Index :=
  seedBox.filter fun r => r 0 ≠ 0 ∧ rationalStencilDiagonal γ₁ γ₂ r ≤ U

theorem mem_diagonalSeed_iff (γ₁ γ₂ U : ℚ) (r : Index)
    (h₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (h₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1) (hU : U ≤ 30) :
    r ∈ diagonalSeed γ₁ γ₂ U ↔ r 0 ≠ 0 ∧ rationalStencilDiagonal γ₁ γ₂ r ≤ U := by
  rw [diagonalSeed,Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have hd : (rationalStencilDiagonal γ₁ γ₂ r : ℝ) ≤ (U : ℝ) := by exact_mod_cast h.2
  rw [rationalStencilDiagonal_cast] at hd
  exact mem_seedBox_of_diagonal_le _ _ _ r
    ⟨by exact_mod_cast h₁.1, by exact_mod_cast h₁.2⟩
    ⟨by exact_mod_cast h₂.1, by exact_mod_cast h₂.2⟩ (by exact_mod_cast hU) hd

attribute [local irreducible] diagonalSeed

def paddedCore (γ₁ γ₂ U : ℚ) : Finset Index :=
  class52Pad (diagonalSeed γ₁ γ₂ U)

def paddedLower (γ₁ γ₂ U : ℚ) : Finset Index :=
  dominantPad (dominantPad (paddedCore γ₁ γ₂ U))

theorem paddedCore_nonzero_axial (γ₁ γ₂ U : ℚ) {r : Index}
    (hr : r ∈ paddedCore γ₁ γ₂ U) : r 0 ≠ 0 := by
  unfold paddedCore at hr
  exact ((mem_class52Pad_iff (diagonalSeed γ₁ γ₂ U) r).mp hr).1

theorem paddedLower_nonzero_axial (γ₁ γ₂ U : ℚ) {r : Index}
    (hr : r ∈ paddedLower γ₁ γ₂ U) : r 0 ≠ 0 := by
  unfold paddedLower at hr
  exact ((mem_dominantPad_iff (dominantPad (paddedCore γ₁ γ₂ U)) r).mp hr).1

theorem paddedCore_subset_paddedLower (γ₁ γ₂ U : ℚ) :
    paddedCore γ₁ γ₂ U ⊆ paddedLower γ₁ γ₂ U := by
  intro r hr
  have h₀ := paddedCore_nonzero_axial γ₁ γ₂ U (r := r) hr
  unfold paddedLower
  exact (mem_dominantPad_iff (dominantPad (paddedCore γ₁ γ₂ U)) r).mpr
    ⟨h₀,Or.inl ((mem_dominantPad_iff (paddedCore γ₁ γ₂ U) r).mpr ⟨h₀,Or.inl hr⟩)⟩

theorem paddedCore_complete (γ₁ γ₂ U : ℚ) (r : Index) (h₀ : r 0 ≠ 0)
    (h₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (h₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1) (hU : U ≤ 30)
    (hd : physicalStencilDiagonal (γ₁ : ℝ) (γ₂ : ℝ) r ≤ (U : ℝ)) :
    r ∈ paddedCore γ₁ γ₂ U := by
  rw [← rationalStencilDiagonal_cast] at hd
  have hq : rationalStencilDiagonal γ₁ γ₂ r ≤ U := by exact_mod_cast hd
  unfold paddedCore
  exact (mem_class52Pad_iff (diagonalSeed γ₁ γ₂ U) r).mpr
    ⟨h₀,Or.inl ((mem_diagonalSeed_iff γ₁ γ₂ U r h₁ h₂ hU).mpr ⟨h₀,hq⟩)⟩

end PeriodicAcoustic.Class61
