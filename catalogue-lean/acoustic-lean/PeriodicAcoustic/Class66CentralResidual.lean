import PeriodicAcoustic.Class66MatchedPhysicalSigned
import PeriodicAcoustic.Class37SmoothAxialCoupling

/-! A bounded residual on the actual central axial rows. The growing
height enters only in the first-order anticommutator. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class66

open Class37 Class43 Class47

attribute [local instance] circleHaarMeasureSpace

/-- The bounded value-space column whose pairing gives the matched
axial residual against every test in the fixed central axial band. -/
def matchedCentralResidual (N : ℕ) (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (a θ₀ θ : ℝ) (W : CellL2 →L[ℂ] CellL2) : CellL2 →L[ℂ] CellL2 :=
  let r : ℝ := 2*Real.pi*a
  let M := axialProfileMultiplier α hα
  let K := fun t : ℝ => (smoothAxialCoupling N (t : ℂ) α hα hs).adjoint
  K r - ((Class56.physicalScale*θ₀^2 : ℝ) : ℂ) • M +
    (Complex.I*((2*Real.pi*θ : ℝ) : ℂ)) • (K (r+1)-K r-M) + W

private theorem realShift_eq_normalized (a z : ℝ) (v : formGraph 0) :
    axialShiftedMomentum ((2*Real.pi*a+z : ℝ) : ℂ) v =
      ((2*Real.pi : ℝ) : ℂ) • matchedNormalizedGraphMomentum a v +
        (z : ℂ) • formGraphValue 0 v := by
  let R : ℂ := ((2*Real.pi : ℝ) : ℂ)
  have hR : R ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs : ((2*Real.pi*a+z : ℝ) : ℂ) = R*(a : ℂ)+(z : ℂ) := by
    dsimp only [R]
    push_cast
    rfl
  change formGraphGrad 0 0 v + ((2*Real.pi*a+z : ℝ) : ℂ) • formGraphValue 0 v =
    R • ((R⁻¹ • formGraphGrad 0 0 + (a : ℂ) • formGraphValue 0) v) +
      (z : ℂ) • formGraphValue 0 v
  rw [hs,add_apply,smul_apply,smul_apply,smul_add,smul_smul,smul_smul,
    mul_inv_cancel₀ hR,one_smul,add_smul]
  abel

private theorem matchedCentralResidual_pairing
    (N : ℕ) (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (a θ₀ θ : ℝ) (W : CellL2 →L[ℂ] CellL2)
    (v u : formGraph 0) (hv : AxialBandSupported N v) :
    inner ℂ (formGraphValue 0 v)
        (matchedCentralResidual N α hα hs a θ₀ θ W (formGraphValue 0 u)) =
      (Class56.physicalScale : ℂ) *
        inner ℂ v (matchedAxialGraphOperator a θ₀ θ (axialProfileMultiplier α hα) u) +
      inner ℂ (formGraphValue 0 v) (W (formGraphValue 0 u)) := by
  let V := formGraphValue 0
  let P := matchedNormalizedGraphMomentum a
  let M := axialProfileMultiplier α hα
  let r : ℝ := 2*Real.pi*a
  let K := fun t : ℝ => (smoothAxialCoupling N (t : ℂ) α hα hs).adjoint
  have hK (z : ℝ) : inner ℂ (V v) (K (r+z) (V u)) =
        inner ℂ (axialShiftedMomentum ((r+z : ℝ) : ℂ) v)
          (M (axialShiftedMomentum ((r+z : ℝ) : ℂ) u)) := by
    simpa only [K,V,M,Complex.conj_ofReal] using
      smoothAxialCoupling_to_center_pairing ((r+z : ℝ) : ℂ) hα hs hv u
  have hK₀ : inner ℂ (V v) (K r (V u)) =
      inner ℂ (axialShiftedMomentum (r : ℂ) v) (M (axialShiftedMomentum (r : ℂ) u)) :=
    by simpa only [add_zero] using hK 0
  have hshift₀ (w : formGraph 0) :
      axialShiftedMomentum (r : ℂ) w = ((2*Real.pi : ℝ) : ℂ) • P w := by
    simpa only [add_zero,Complex.ofReal_zero,zero_smul] using realShift_eq_normalized a 0 w
  have hshift₁ (w : formGraph 0) :
      axialShiftedMomentum ((r+1 : ℝ) : ℂ) w = ((2*Real.pi : ℝ) : ℂ) • P w + V w := by
    simpa only [Complex.ofReal_one,one_smul] using realShift_eq_normalized a 1 w
  change inner ℂ (V v)
      ((K r - ((Class56.physicalScale*θ₀^2 : ℝ) : ℂ) • M +
        (Complex.I*((2*Real.pi*θ : ℝ) : ℂ)) • (K (r+1)-K r-M) + W) (V u)) = _
  rw [matchedAxialGraphOperator_pair]
  simp only [add_apply,sub_apply,smul_apply,inner_add_right,inner_sub_right,inner_smul_right]
  simp only [hK₀,hK 1,hshift₀,hshift₁,P,V,M,map_add,map_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  unfold Class56.physicalScale
  push_cast
  ring

/-- On the central band the entire difference from the transverse
reference is realized by a bounded operator on the physical L² values. -/
theorem matchedStationaryGraphPencil_center_pairing
    (N : ℕ) (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (β c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (h0 : BoundedField (stationaryField 0 G c))
    (E a θ₀ θ : ℝ) (W : CellL2 →L[ℂ] CellL2)
    (v u : formGraph 0) (hv : AxialBandSupported N v) :
    inner ℂ v (matchedStationaryGraphPencil α hα G β c hA E a θ₀ θ W u) =
      inner ℂ v (formPencil (stationaryField 0 G c) h0 E (linkedPhase β c 0) u) +
        inner ℂ (formGraphValue 0 v)
          (matchedCentralResidual N α hα hs a θ₀ θ W (formGraphValue 0 u)) := by
  rw [matchedStationaryGraphPencil_pairing α hα G hG β c hA h0 E a θ₀ θ W v u,
    matchedCentralResidual_pairing N α hα hs a θ₀ θ W v u hv]
  ring

/-- An explicit row bound, independent of the real transverse phase and
with at most linear growth in the normalized height. -/
theorem matchedCentralResidual_opNorm_le
    (N : ℕ) (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (a θ₀ θ : ℝ) (W : CellL2 →L[ℂ] CellL2) :
    let r : ℝ := 2*Real.pi*a
    let M := axialProfileMultiplier α hα
    let D := smoothL2Mul (scalarMomentum 0 (fun x => (α x : ℂ))) (smooth_scalarMomentum hs 0)
    let B := fun t : ℝ => ‖M‖*(2*Real.pi*N+|t|)^2+‖D‖*(2*Real.pi*N+|t|)
    ‖matchedCentralResidual N α hα hs a θ₀ θ W‖ ≤
      B r + Class56.physicalScale*θ₀^2*‖M‖ +
        (2*Real.pi*|θ|)*(B (r+1)+B r+‖M‖) + ‖W‖ := by
  intro r M D B
  let K := fun t : ℝ => (smoothAxialCoupling N (t : ℂ) α hα hs).adjoint
  have hK (t : ℝ) : ‖K t‖ ≤ B t := by
    rw [show K t = (smoothAxialCoupling N (t : ℂ) α hα hs).adjoint by rfl,
      ContinuousLinearMap.adjoint.norm_map]
    simpa only [B,M,D,Complex.norm_real,Real.norm_eq_abs] using
      smoothAxialCoupling_opNorm_le N (t : ℂ) α hα hs
  change ‖K r - ((Class56.physicalScale*θ₀^2 : ℝ) : ℂ) • M +
      (Complex.I*((2*Real.pi*θ : ℝ) : ℂ)) • (K (r+1)-K r-M) + W‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ?_ (le_refl _))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply (norm_sub_le _ _).trans
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by
      unfold Class56.physicalScale
      positivity)]
    exact add_le_add (hK r) (le_refl _)
  · rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg
      (show 0 ≤ 2*Real.pi by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hK (r+1)) (hK r))) (le_refl _))

end PeriodicAcoustic.Class66
