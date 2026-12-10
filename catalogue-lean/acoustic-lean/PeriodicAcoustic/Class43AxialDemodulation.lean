import PeriodicAcoustic.Class41LayeredShellMatrix
import PeriodicAcoustic.Class38LayeredPhysicalCross

/-! A compressed axial slice of the scalar profile is an exact
demodulated physical multiplier on the zero axial row. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class43

open Class35 Class37 Class38

attribute [local instance] circleHaarMeasureSpace

/-- Lift the Fourier coefficient at one axial lag, using the transverse
variables as the free coordinates. -/
def axialSliceLiftedSymbol (d : Cell → ℝ) (hd : Continuous d) (j : ℤ) : C(Cell,ℂ) :=
  ⟨fun x => axialSliceFourierCoeff d (transversePoint x) j,
    (axialSliceFourierCoeff_continuous d hd j).comp
      (continuous_pi fun i => continuous_apply i.succ)⟩

private theorem axialZero_supported {u : CellL2} (hu : axialL2Projection 0 u = u) :
    AxialL2SupportedOn {0} u := by
  intro n hn
  change n 0 ≠ 0 at hn
  have h := axialL2Projection_coeff 0 u n
  rw [hu,ite_eq_right hn] at h
  exact h

private theorem axialCharacter_supported {u : CellL2} (hu : axialL2Projection 0 u = u) (j : ℤ) :
    AxialL2SupportedOn {j} (characterL2Mul (axialSectorCharacter j) u) := by
  intro n hn
  rw [characterL2Mul_coeff]
  exact axialZero_supported hu (n-axialSectorCharacter j) (by
    change n 0-j ≠ 0
    change n 0 ≠ j at hn
    omega)

private theorem transverseSectorForcing_character (j : ℤ) (u : CellL2) :
    transverseSectorForcing j (characterL2Mul (axialSectorCharacter j) u) =
      transverseSectorForcing 0 u := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr]
  have h₁ := transverseSectorForcing_coeff j (characterL2Mul (axialSectorCharacter j) u) (Fin.cases j n) rfl
  change mFourierCoeff (transverseSectorForcing j (characterL2Mul (axialSectorCharacter j) u)) n = _ at h₁
  have h₂ := transverseSectorForcing_coeff 0 u (Fin.cases 0 n) rfl
  change mFourierCoeff (transverseSectorForcing 0 u) n = _ at h₂
  rw [h₁,h₂,characterL2Mul_coeff]
  congr 1
  funext i
  exact Fin.cases (by simp [axialSectorCharacter]) (fun _ => by simp [axialSectorCharacter]) i

private theorem transverseL2Lift_sectorForcing_zero {u : CellL2} (hu : axialL2Projection 0 u = u) :
    transverseL2Lift (transverseSectorForcing 0 u) = u := by
  rw [transverseL2Lift_sectorForcing,hu]
  have h0 : -axialSectorCharacter 0 = 0 := by
    funext i
    exact Fin.cases (by simp [axialSectorCharacter]) (fun _ => by simp [axialSectorCharacter]) i
  rw [h0]
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,charMul_coeff,sub_zero]

private theorem inner_axialSliceLiftedSymbol_eq_integral (d : Cell → ℝ) (hd : Continuous d)
    (j : ℤ) (v u : TransverseL2) :
    inner ℂ (transverseL2Lift v) (continuousScalarL2Mul (axialSliceLiftedSymbol d hd j)
      (transverseL2Lift u)) =
      ∫ y : TransverseCell, axialSliceFourierCoeff d y j * (conj (v y)*u y) := by
  let h (y : TransverseCell) : ℂ := axialSliceFourierCoeff d y j * (conj (v y)*u y)
  have hh : AEStronglyMeasurable h (volume : Measure TransverseCell) :=
    (axialSliceFourierCoeff_continuous d hd j).aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.memLp v).1).mul (Lp.memLp u).1)
  have hp := transversePoint_measurePreserving
  rw [L2.inner_def]
  calc
    _ = ∫ x : Cell, h (transversePoint x) := by
      apply integral_congr_ae
      filter_upwards [continuousScalarL2Mul_ae (axialSliceLiftedSymbol d hd j) (transverseL2Lift u),
        transverseL2Lift_ae v,transverseL2Lift_ae u] with x hx hv hu
      rw [RCLike.inner_apply,hx,hv,hu]
      change (axialSliceFourierCoeff d (transversePoint x) j*u (transversePoint x)) *
        conj (v (transversePoint x)) = h (transversePoint x)
      dsimp only [h]
      ring
    _ = _ := by
      simpa only [hp.map_eq] using
        (integral_map hp.aemeasurable (by rw [hp.map_eq]; exact hh)).symm

/-- On zero-axial test and input functions, the demodulated physical
multiplier has precisely the axial slice pairing. -/
theorem axialSliceLiftedSymbol_inner_eq_demodulated
    (d : Cell → ℝ) (hd : Continuous d) (j : ℤ) {v u : CellL2}
    (hv : axialL2Projection 0 v = v) (hu : axialL2Projection 0 u = u) :
    inner ℂ v (continuousScalarL2Mul (axialSliceLiftedSymbol d hd j) u) =
      inner ℂ v (characterL2Mul (-axialSectorCharacter j) (axialProfileMultiplier d hd u)) := by
  rw [characterL2Mul_inner_move,neg_neg,axialProfileMultiplier_pair_eq_slice d hd
    (axialCharacter_supported hv j) (axialZero_supported hu),transverseSectorForcing_character,sub_zero]
  have hh := inner_axialSliceLiftedSymbol_eq_integral d hd j
    (transverseSectorForcing 0 v) (transverseSectorForcing 0 u)
  rwa [transverseL2Lift_sectorForcing_zero hv,transverseL2Lift_sectorForcing_zero hu] at hh

/-- Multiplication by a lifted axial slice and demodulation of the
physical profile have identical compressions between operators with
zero axial support on their right ranges. -/
theorem axialSliceLiftedSymbol_sandwich_eq_demodulated
    (d : Cell → ℝ) (hd : Continuous d) (j : ℤ) (P Q : CellL2 →L[ℂ] CellL2)
    (hP : ∀ x, axialL2Projection 0 (P.adjoint x) = P.adjoint x)
    (hQ : ∀ x, axialL2Projection 0 (Q x) = Q x) :
    P.comp ((continuousScalarL2Mul (axialSliceLiftedSymbol d hd j)).comp Q) =
      P.comp ((characterL2Mul (-axialSectorCharacter j)).comp ((axialProfileMultiplier d hd).comp Q)) := by
  ext x : 1
  apply ext_inner_left ℂ
  intro y
  simp only [ContinuousLinearMap.comp_apply]
  simpa only [ContinuousLinearMap.adjoint_inner_left] using
    axialSliceLiftedSymbol_inner_eq_demodulated d hd j (hP y) (hQ x)


/-- Demodulation followed by multiplication is the literal continuous
product symbol used in the winding approximation. -/
theorem axialProfileMultiplier_demodulated_eq_symbol
    (d : Cell → ℝ) (hd : Continuous d) (j : ℤ) :
    (characterL2Mul (-axialSectorCharacter j)).comp (axialProfileMultiplier d hd) =
      continuousScalarL2Mul ⟨fun x => mFourier (-axialSectorCharacter j) x*(d x : ℂ),
        (mFourier (-axialSectorCharacter j)).continuous.mul (Complex.continuous_ofReal.comp hd)⟩ := by
  ext u : 1
  apply Lp.ext
  let s := mFourier (-axialSectorCharacter j)
  let f : C(Cell,ℂ) := ⟨fun x => s x*(d x : ℂ),
    s.continuous.mul (Complex.continuous_ofReal.comp hd)⟩
  filter_upwards [characterL2Mul_ae (-axialSectorCharacter j) (axialProfileMultiplier d hd u),
    fieldEntryCLM_ae (fun x _ _ => d x) (continuous_boundedField (fun _ _ => hd)) 0 0 u,
    continuousScalarL2Mul_ae f u] with x h₁ h₂ h₃
  change characterL2Mul (-axialSectorCharacter j) (axialProfileMultiplier d hd u) x =
    continuousScalarL2Mul f u x
  change axialProfileMultiplier d hd u x = (d x : ℂ)*u x at h₂
  rw [h₁,h₂,h₃]
  change s x*((d x : ℂ)*u x) = s x*(d x : ℂ)*u x
  rw [mul_assoc]
end PeriodicAcoustic.Class43