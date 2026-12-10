import PeriodicAcoustic.Class67SeparatedGraph
import PeriodicAcoustic.Class66MatchedPhysicalSigned

/-! A fixed positive matching scale gives a common high-energy
stationary-metric graph gap for all real transverse phases. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class67

open Class37 Class43 Class47 Class60 Class66

attribute [local instance] circleHaarMeasureSpace

theorem abs_axialMomentum_half_le (n : ℤ) : (1/2 : ℝ) ≤ |Class60.axialMomentum (1/2) n| := by
  unfold Class60.axialMomentum
  by_cases hn : 0 ≤ n
  · have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem matchedStationaryGraphPencil_signed_lower
    (b : Cell → ℝ) (hb : Continuous b) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (β c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField b G c)) (h0 : BoundedField (stationaryField 0 G c))
    (E δ θ₀ θ : ℝ) (hδ : 0 ≤ δ) (hθ : 0 < θ) (W : CellL2 →L[ℂ] CellL2)
    (hHalf : AxialHalfGap b hb (1/2) δ)
    (hS : Summable (fun j => oppositeLagWeight θ₀ j * axialSliceEnvelope b hb j))
    (u : formGraph 0) :
    (Class56.physicalScale * (δ / 2) -
        (Class56.physicalScale * oppositeBudget b hb θ₀ + ‖W‖) / θ) * ‖formGraphValue 0 u‖^2 ≤
      (inner ℂ (matchedAxialGraphSign (1/2) u)
        (matchedStationaryGraphPencil b hb G β c hA E (1/2) θ₀ θ W u)).im / θ := by
  rw [matchedStationaryGraphPencil_signed_eq b hb G hG β c hA h0]
  have hScale : 0 ≤ Class56.physicalScale := by unfold Class56.physicalScale; positivity
  have hAx := matchedPhysicalSignedAxialForm_lower b hb (1/2) (1/2) δ θ₀ θ hδ hθ
    abs_axialMomentum_half_le hHalf hS u
  have hAx' := mul_le_mul_of_nonneg_left hAx hScale
  let f := formGraphValue 0 u
  let v := formGraphValue 0 (matchedAxialGraphSign (1/2) u)
  have hV : ‖v‖ ≤ ‖f‖ := (matchedAxialGraphSign_value_norm (1/2) u).le
  have hW := abs_dividedSignedPotential_le W f v hV 1 θ θ (‖f‖^2)
    zero_lt_one hθ le_rfl (by rw [one_mul])
  rw [mul_one] at hW
  change |(inner ℂ v (W f)).im / θ| ≤ _ at hW
  have he : (Class56.physicalScale * (δ / 2) -
      (Class56.physicalScale * oppositeBudget b hb θ₀ + ‖W‖) / θ) * ‖f‖^2 =
      Class56.physicalScale * ((δ * (1/2) - oppositeBudget b hb θ₀ / θ) * ‖f‖^2) -
        (‖W‖ / θ) * ‖f‖^2 := by rw [add_div, mul_div_assoc]; ring
  change _ * ‖f‖^2 ≤ _ + (inner ℂ v (W f)).im / θ
  rw [he]
  linarith only [hAx', (abs_le.mp hW).1]

theorem matchedStationaryGraphPencil_injective
    (b : Cell → ℝ) (hb : Continuous b) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (β c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField b G c)) (h0 : BoundedField (stationaryField 0 G c))
    (E δ θ₀ θ : ℝ) (hδ : 0 ≤ δ) (hθ : 0 < θ) (W : CellL2 →L[ℂ] CellL2)
    (hHalf : AxialHalfGap b hb (1/2) δ)
    (hS : Summable (fun j => oppositeLagWeight θ₀ j * axialSliceEnvelope b hb j))
    (hBound : (Class56.physicalScale * oppositeBudget b hb θ₀ + ‖W‖) / θ <
      Class56.physicalScale * (δ / 2)) :
    Function.Injective (matchedStationaryGraphPencil b hb G β c hA E (1/2) θ₀ θ W) := by
  let P := matchedStationaryGraphPencil b hb G β c hA E (1/2) θ₀ θ W
  have hKer (u : formGraph 0) (hu : P u = 0) : u = 0 := by
    apply formGraph_zero_of_value_zero
    have h := matchedStationaryGraphPencil_signed_lower b hb G hG β c hA h0 E δ θ₀ θ
      hδ hθ W hHalf hS u
    change _ ≤ (inner ℂ (matchedAxialGraphSign (1/2) u) (P u)).im / θ at h
    rw [hu, inner_zero_right, Complex.zero_im, zero_div] at h
    by_contra hn
    exact (mul_pos (sub_pos.mpr hBound) (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge h
  intro x y h
  apply sub_eq_zero.mp
  apply hKer
  exact map_sub P x y |>.trans (sub_eq_zero.mpr h)

/-- A common lower matching reserve, opposite-sign budget, scalar
potential cap and same-sign gap give one high-energy threshold. -/
theorem exists_uniform_stationaryMatchedGraph_injective (δ K U γmin : ℝ)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hU : 0 ≤ U) (hγmin : 0 < γmin) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧
      ∀ (b : Cell → ℝ) (hb : Continuous b) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
        (_hG : ∀ y i j, G y i j = G y j i) (c : Fin 2 → ℝ)
        (hA : BoundedField (stationaryField b G c)) (_h0 : BoundedField (stationaryField 0 G c))
        (γ τ₀ : ℝ) (_ : γmin ≤ γ)
        (W : CellL2 →L[ℂ] CellL2) (_ : ‖W‖ ≤ U)
        (_ : AxialHalfGap b hb (1/2) δ)
        (_ : Summable (fun j => oppositeLagWeight (τ₀ / (2 * Real.pi)) j * axialSliceEnvelope b hb j))
        (_ : oppositeBudget b hb (τ₀ / (2 * Real.pi)) ≤ K)
        (E : ℝ) (_ : E₀ ≤ E) (β : Fin 2 → ℝ),
        Function.Injective (matchedStationaryGraphPencil b hb G β c hA E (1/2)
          (τ₀ / (2 * Real.pi)) (matchedHeight τ₀ γ E / (2 * Real.pi)) W) := by
  let S := Class56.physicalScale
  let R := 2 * Real.pi
  let C := S * (δ / 2)
  let θmin := 1 + (S * K + U) / C
  have hS : 0 < S := by dsimp [S, Class56.physicalScale]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hθmin : 0 < θmin := by dsimp [θmin]; positivity
  refine ⟨(R * θmin)^2 / γmin, by positivity, ?_⟩
  intro b hb G hG c hA h0 γ τ₀ hγ W hW hHalf hSumm hBudget E hE β
  let θ := matchedHeight τ₀ γ E / R
  have hGe : 0 < γ := hγmin.trans_le hγ
  have hEn : 0 ≤ E := (by positivity : 0 ≤ (R * θmin)^2 / γmin).trans hE
  have hθge : θmin ≤ θ := by
    apply (le_div_iff₀ hR).mpr
    have h := (div_le_iff₀ hγmin).mp hE
    rw [matchedHeight]
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    have h₂ := mul_le_mul_of_nonneg_right hγ hEn
    rw [mul_comm E γmin] at h
    linarith only [h, h₂, sq_nonneg τ₀]
  have hθ : 0 < θ := hθmin.trans_le hθge
  refine matchedStationaryGraphPencil_injective b hb G hG β c hA h0 E δ (τ₀ / R) θ
    hδ.le hθ W hHalf hSumm ?_
  have hBound := add_le_add (mul_le_mul_of_nonneg_left hBudget hS.le) hW
  have hStrict : S * K + U < C * θmin := by
    dsimp only [θmin]
    rw [mul_add, mul_one, ← mul_div_assoc, mul_comm C (S * K + U),
      mul_div_cancel_right₀ _ hC.ne']
    linarith
  apply (div_lt_iff₀ hθ).mpr
  exact hBound.trans_lt (hStrict.trans_le (mul_le_mul_of_nonneg_left hθge hC.le))

end PeriodicAcoustic.Class67
