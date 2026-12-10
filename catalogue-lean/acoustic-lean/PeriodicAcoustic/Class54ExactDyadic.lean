import PeriodicAcoustic.Class54WideEndpointReplay
import PeriodicAcoustic.Class52ExactRationalGrid

/-! Exact eighth-grid initialization for both wider endpoint rules. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class52.WideWindowRow

open IntervalReplay

private theorem shiftedDiagonal_eighth (r : WideWindowRow) (e : ℕ) (i j : Index) :
    ∃ z : ℤ, (if i = j then 50*(rationalStencilDiagonal r.gamma1 r.gamma2 i-(e : ℚ)/100)
      else 0) = (z : ℚ)/8 := by
  by_cases h : i = j
  · rw [ite_eq_left h]
    refine ⟨32*(i 0)^2+25*(8*i 1+(r.gamma1Quarter : ℤ))^2+
      25*(8*i 2+(r.gamma2Quarter : ℤ))^2-4*e,?_⟩
    apply (eq_div_iff (by norm_num : (8 : ℚ) ≠ 0)).mpr
    calc
      _ = 400*(rationalStencilDiagonal r.gamma1 r.gamma2 i-(e : ℚ)/100) := by ring
      _ = _ := r.diagonal_eighthInteger e i
  · rw [ite_eq_right h]
    exact ⟨0,by simp⟩

private theorem addIntegerParts_eighth {d : ℚ} (h : ∃ z : ℤ, d = (z : ℚ)/8)
    (a b : ℤ) :
    ∃ x y : ℤ, (d+(a : ℚ),(b : ℚ)) = ((x : ℚ)/8,(y : ℚ)/8) := by
  obtain ⟨z,rfl⟩ := h
  refine ⟨z+8*a,8*b,Prod.ext ?_ ?_⟩ <;> push_cast <;> ring

theorem sourceEndpoint_scaledEntry_eighth (r : WideWindowRow) (lower : Bool) (i j : Index) :
    ∃ x y : ℤ, (r.sourceEndpoint lower).scaledEntry i j = ((x : ℚ)/8,(y : ℚ)/8) := by
  cases lower
  · change ∃ x y : ℤ, scaledGaussianMatrixEntry r.gamma1 r.gamma2 r.lower
      r.upperIndices false i j = ((x : ℚ)/8,(y : ℚ)/8)
    exact addIntegerParts_eighth (shiftedDiagonal_eighth r r.lowerHundredth i j) _ _
  · change ∃ x y : ℤ, (if r.dominantOnlyLower = true then
        cachedGaussianHybridEntry r.gamma1 r.gamma2 r.upper r.upperIndices r.lowerIndices
      else scaledGaussianMatrixEntry r.gamma1 r.gamma2 r.upper r.lowerIndices true) i j =
        ((x : ℚ)/8,(y : ℚ)/8)
    by_cases h : r.dominantOnlyLower = true
    · rw [ite_eq_left h,cachedGaussianHybridEntry_eq]
      exact addIntegerParts_eighth (shiftedDiagonal_eighth r r.upperHundredth i j) _ _
    · rw [ite_eq_right h]
      exact addIntegerParts_eighth (shiftedDiagonal_eighth r r.upperHundredth i j) _ _

/-- Both components of the 72-bit initial enclosure are exact singletons. -/
theorem sourceEndpoint_enclose_eighth (r : WideWindowRow) (lower : Bool) (i j : Index) :
    ∃ x y : ℤ, encloseGaussian ((r.sourceEndpoint lower).scaledEntry i j) =
      ⟨⟨x*2^69,x*2^69⟩,⟨y*2^69,y*2^69⟩⟩ := by
  obtain ⟨x,y,h⟩ := r.sourceEndpoint_scaledEntry_eighth lower i j
  exact ⟨x,y,by simp only [h,encloseGaussian,encloseRat_eighth]⟩

end PeriodicAcoustic.Class52.WideWindowRow
