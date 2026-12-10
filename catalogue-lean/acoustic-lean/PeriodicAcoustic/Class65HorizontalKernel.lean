import PeriodicAcoustic.Class49StripResolvent
import PeriodicAcoustic.Class65NormalizedRows

/-! Horizontal fibers of a physical Class 65 Fourier kernel, and the
detuned inverse estimate on each vertical layer of the source strip. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ENNReal

namespace PeriodicAcoustic.Class65

open Class49.AnalyticStrip

attribute [local instance] circleHaarMeasureSpace

/-- A horizontal Fourier sequence at fixed axial and vertical labels. -/
def horizontalFourierRow (f : CellL2) (n r : ℤ) : Horizontal := by
  refine ⟨fun m => mFourierCoeff f (Class49.g n m r), memℓp_gen ?_⟩
  have hi : Function.Injective (fun m : ℤ => Class49.g n m r) := by
    intro m j h
    simpa [Class49.g] using congrFun h (1 : Fin 3)
  have h := (hasSum_sq_mFourierCoeff f).summable.comp_injective hi
  simpa only [Function.comp_def, ENNReal.toReal_ofNat, Real.rpow_two] using h

@[simp] theorem horizontalFourierRow_apply (f : CellL2) (n r m : ℤ) :
    horizontalFourierRow f n r m = mFourierCoeff f (Class49.g n m r) := rfl

/-- Exact translation of a horizontal Fourier sequence. -/
def horizontalShift (h : ℤ) (u : Horizontal) : Horizontal := by
  refine ⟨fun m => u (m-h), memℓp_gen ?_⟩
  have hs := (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  exact hs.comp_injective (show Function.Injective (fun m : ℤ => m-h) from by
    intro m j hm
    change m-h = j-h at hm
    omega)

@[simp] theorem horizontalShift_apply (h : ℤ) (u : Horizontal) (m : ℤ) :
    horizontalShift h u m = u (m-h) := rfl

theorem horizontalShift_norm (h : ℤ) (u : Horizontal) : ‖horizontalShift h u‖ = ‖u‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  congr 1
  simp only [horizontalShift_apply, sub_eq_add_neg]
  exact (Equiv.addRight (-h : ℤ)).tsum_eq (fun m : ℤ => ‖u m‖ ^ (2 : ℝ≥0∞).toReal)

def zeroVerticalPhase (β : ℝ) : Class59.TransversePhase := ![β,0]

theorem freeTransverseEnergy_zeroVerticalPhase (β : ℝ) (m r : ℤ) :
    Class59.freeTransverseEnergy (zeroVerticalPhase β) (Fin.tail (Class49.g 0 m r)) =
      ((m : ℝ)+β)^2+(r : ℝ)^2 := by
  norm_num [Class59.freeTransverseEnergy, Class59.transverseMomentum, Class59.transverseRadiusSq,
    zeroVerticalPhase, Class49.g, Fin.tail, Fin.sum_univ_two, pow_two, Matrix.cons_val_two]

namespace DetuningRegime

def axialHopScalar (p : DetuningRegime) (n : ℤ) (a : Class59.AxialHop) : ℂ :=
  p.normalizedAxialMomentum n*Class49.tensor.coefficient (Class59.axialHopLabel a) 0 0*
    p.normalizedAxialMomentum (n-Class59.axialHopLabel a 0)

def horizontalHop (p : DetuningRegime) (f : CellL2) (n r : ℤ) (a : Class59.AxialHop) :
    Horizontal :=
  p.axialHopScalar n a • horizontalShift (Class59.axialHopLabel a 1)
    (horizontalFourierRow f (n-Class59.axialHopLabel a 0) (r-Class59.axialHopLabel a 2))

def horizontalForce (p : DetuningRegime) (f : CellL2) (n r : ℤ) : Horizontal :=
  ∑ a : Class59.AxialHop, p.horizontalHop f n r a

theorem horizontalForce_apply (p : DetuningRegime) (f : CellL2) (n r m : ℤ) :
    p.horizontalForce f n r m = ∑ a : Class59.AxialHop, p.axialHopScalar n a *
      mFourierCoeff f (Class49.g (n-Class59.axialHopLabel a 0)
        (m-Class59.axialHopLabel a 1) (r-Class59.axialHopLabel a 2)) := by
  simp only [horizontalForce, horizontalHop, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, horizontalShift_apply, horizontalFourierRow_apply]

private theorem sub_axialHopLabel (n m r : ℤ) (a : Class59.AxialHop) :
    Class49.g n m r - Class59.axialHopLabel a =
      Class49.g (n-Class59.axialHopLabel a 0) (m-Class59.axialHopLabel a 1)
        (r-Class59.axialHopLabel a 2) := by
  funext i
  fin_cases i <;> simp [Class49.g]

/-- The horizontal forcing assembled from the exact physical Fourier hops
agrees pointwise with the axial part of the original pencil. -/
theorem horizontalForce_apply_eq_normalized (p : DetuningRegime) (f : CellL2) (n r m : ℤ) :
    p.horizontalForce f n r m = ∑ j ∈ Class49.tensor.outgoing (Class49.g n m r),
      p.normalizedAxialEntry (Class49.g n m r) j*mFourierCoeff f j := by
  rw [Class59.outgoing_eq_map_axialHopInput, Finset.sum_map, horizontalForce_apply]
  apply Finset.sum_congr rfl
  intro a _
  change p.axialHopScalar n a * _ = p.normalizedAxialEntry (Class49.g n m r)
    (Class49.g n m r - Class59.axialHopLabel a) *
      mFourierCoeff f (Class49.g n m r - Class59.axialHopLabel a)
  rw [normalizedAxialEntry, sub_sub_cancel, sub_axialHopLabel]
  simp [axialHopScalar, Class49.g]

theorem horizontalRowEquation_of_kernel (p : DetuningRegime) (β e : ℝ)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0) (n r : ℤ) :
    RowEquation β e r (horizontalFourierRow (formGraphValue 0 u) n r)
      (-p.horizontalForce (formGraphValue 0 u) n r) := by
  intro m
  have h := p.normalizedAxialRow_of_kernel e (zeroVerticalPhase β) u hu (Class49.g n m r)
  have ht : Fin.tail (Class49.g n m r) = Fin.tail (Class49.g 0 m r) := by
    funext j
    fin_cases j <;> rfl
  rw [← p.horizontalForce_apply_eq_normalized, ht, freeTransverseEnergy_zeroVerticalPhase] at h
  change (horizontalSymbol β e r m : ℂ)*mFourierCoeff (formGraphValue 0 u) (Class49.g n m r) =
    -p.horizontalForce (formGraphValue 0 u) n r m
  exact eq_neg_of_add_eq_zero_right h

theorem horizontalDetuned_of_avoid (p : DetuningRegime) {e β : ℝ}
    (hβ : Class62.HorizontalSquaresAvoid e p.lowerOffset p.upperMargin β) :
    Detuned β e p.strip p.upperMargin p.lowerMargin := by
  apply detuned_of_squares
  · cases p <;> norm_num [upperMargin]
  · cases p <;> norm_num [lowerMargin]
  · intro m
    have h : ((m : ℝ)+β)^2 < e-(p.lowerOffset : ℝ) ∨
        e+(p.upperMargin : ℝ) < ((m : ℝ)+β)^2 := by
      by_cases hLow : ((m : ℝ)+β)^2 < e-(p.lowerOffset : ℝ)
      · exact Or.inl hLow
      · exact Or.inr (lt_of_not_ge fun hHigh => hβ m ⟨le_of_not_gt hLow,hHigh⟩)
    simpa [lowerOffset, sub_add_eq_sub_sub] using h

/-- The detuned horizontal equation of the physical kernel controls the
norm of each fixed axial and vertical Fourier fiber. -/
theorem horizontalGap_mul_norm_le_force (p : DetuningRegime) {e β : ℝ}
    (hβ : Class62.HorizontalSquaresAvoid e p.lowerOffset p.upperMargin β)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0)
    (n r : ℤ) (hr : r.natAbs ≤ p.strip) :
    (p.verticalGap r : ℝ)*‖horizontalFourierRow (formGraphValue 0 u) n r‖ ≤
      ‖p.horizontalForce (formGraphValue 0 u) n r‖ := by
  have hrR : |(r : ℝ)| ≤ (p.strip : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hr
  have h := (p.horizontalDetuned_of_avoid hβ).row_bound r hrR _ _
    (p.horizontalRowEquation_of_kernel β e u hu n r)
  rw [norm_neg] at h
  simpa only [p.verticalGap_cast hr, layerGap, lowerOffset, Nat.cast_add, Nat.cast_pow] using h

end DetuningRegime
end PeriodicAcoustic.Class65
