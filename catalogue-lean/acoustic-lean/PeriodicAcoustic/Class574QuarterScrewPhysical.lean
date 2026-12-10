import PeriodicAcoustic.Class42WoundTranslation
import PeriodicAcoustic.CoordinateReflection
import PeriodicAcoustic.Class574SectorMultiplicity

/-! The physical quarter screw on the axial Bloch line. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class574

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- A positive quarter rotation of the two transverse coordinates. -/
def quarterRotation {X : Type*} [Neg X] (x : Fin 3 → X) : Fin 3 → X :=
  ![x 0, -x 2, x 1]

@[simp] theorem quarterRotation_zero {X : Type*} [Neg X] (x : Fin 3 → X) :
    quarterRotation x 0 = x 0 := rfl

@[simp] theorem quarterRotation_one {X : Type*} [Neg X] (x : Fin 3 → X) :
    quarterRotation x 1 = -x 2 := rfl

@[simp] theorem quarterRotation_two {X : Type*} [Neg X] (x : Fin 3 → X) :
    quarterRotation x 2 = x 1 := rfl

private def quarterSwap : Cell ≃ᵐ Cell :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => UnitAddCircle) swap12.symm

private def quarterRotationEquiv : Cell ≃ᵐ Cell :=
  quarterSwap.trans (coordinateReflectionEquiv 1)

private theorem quarterRotationEquiv_apply (x : Cell) :
    quarterRotationEquiv x = quarterRotation x := by
  funext i
  change coordinateReflection 1 (quarterSwap x) i = quarterRotation x i
  have hs (j : Fin 3) : quarterSwap x j = x (swap12 j) := by
    simp [quarterSwap,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  fin_cases i <;> simp [coordinateReflection,hs,swap12,Equiv.swap_apply_of_ne_of_ne]

private theorem quarterRotationEquiv_preserving :
    MeasurePreserving quarterRotationEquiv (volume : Measure Cell) volume := by
  exact (coordinateReflection_measurePreserving 1).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => UnitAddCircle) swap12.symm)

theorem quarterRotation_measurePreserving :
    MeasurePreserving (quarterRotation (X := UnitAddCircle)) (volume : Measure Cell) volume := by
  rw [← funext quarterRotationEquiv_apply]
  exact quarterRotationEquiv_preserving

theorem quarterRotation_integral (f : Cell → ℂ) :
    (∫ x, f (quarterRotation x)) = ∫ x, f x := by
  simp_rw [← quarterRotationEquiv_apply]
  exact quarterRotationEquiv_preserving.integral_comp quarterRotationEquiv.measurableEmbedding f

/-- Haar-preserving pullback by the transverse rotation. -/
def quarterRotationValue : CellL2 →ₗᵢ[ℂ] CellL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ quarterRotation quarterRotation_measurePreserving

theorem quarterRotationValue_ae (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), quarterRotationValue u x = u (quarterRotation x) :=
  Lp.coeFn_compMeasurePreserving u quarterRotation_measurePreserving

theorem wave_quarterRotation (n : Index) (x : Cell) :
    mFourier (-quarterRotation n) (quarterRotation x) = mFourier (-n) x := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_three, Pi.neg_apply,
    quarterRotation_zero,quarterRotation_one,quarterRotation_two,neg_neg,
    fourier_apply,smul_neg,neg_smul]
  ring

theorem quarterRotationValue_coeff (u : CellL2) (n : Index) :
    mFourierCoeff (quarterRotationValue u) n = mFourierCoeff u (quarterRotation n) := by
  unfold mFourierCoeff
  rw [← quarterRotation_integral (fun x => mFourier (-quarterRotation n) x • u x)]
  apply integral_congr_ae
  filter_upwards [quarterRotationValue_ae u] with x hx
  rw [hx,wave_quarterRotation]

/-- Real axial phase with zero transverse phase. -/
def screwAxialPhase (s : ℝ) : Phase := ![s,0,0]

/-- The concrete screw on the torus, in the periodic axial gauge. -/
def quarterScrewMap (x : Cell) : Cell :=
  quarterRotation x + coordinateShift 0 (1/4)

/-- Physical screw pullback with the scalar axial Bloch factor. -/
def quarterScrewValue (s : ℝ) : CellL2 →ₗ[ℂ] CellL2 :=
  quarterRotationValue.toLinearMap.comp (Class42.axialShift (screwAxialPhase s) (1/4))

theorem quarterScrewValue_coeff (s : ℝ) (u : CellL2) (n : Index) :
    mFourierCoeff (quarterScrewValue s u) n =
      Complex.exp (((2*Real.pi*(n 0 : ℝ)+s : ℝ) : ℂ)*Complex.I*(1/4)) *
        mFourierCoeff u (quarterRotation n) := by
  change mFourierCoeff (quarterRotationValue (Class42.axialShift (screwAxialPhase s) (1/4) u)) n = _
  rw [quarterRotationValue_coeff,Class42.axialShift_coeff]
  norm_num [momentum,screwAxialPhase]

theorem quarterScrewValue_ae (s : ℝ) (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), quarterScrewValue s u x =
      Complex.exp ((s : ℂ)*Complex.I*(1/4)) * u (quarterScrewMap x) := by
  have ha : ∀ᵐ x ∂(volume : Measure Cell), Class42.axialShift (screwAxialPhase s) (1/4) u x =
      Complex.exp ((s : ℂ)*Complex.I*(1/4)) * u (x+coordinateShift 0 (1/4)) := by
    filter_upwards [Lp.coeFn_smul (Complex.exp ((s : ℂ)*Complex.I*(1/4)))
      (Class42.cellTranslation (coordinateShift 0 (1/4)) u),
      Class42.cellTranslation_ae (coordinateShift 0 (1/4)) u] with x h₁ h₂
    rw [Class42.axialShift,LinearMap.smul_apply,LinearIsometry.coe_toLinearMap]
    norm_num [screwAxialPhase]
    rw [h₁,Pi.smul_apply,smul_eq_mul,h₂]
  filter_upwards [quarterRotationValue_ae (Class42.axialShift (screwAxialPhase s) (1/4) u),
    quarterRotation_measurePreserving.quasiMeasurePreserving.ae ha] with x h₁ h₂
  exact h₁.trans h₂

private theorem transverseConstant_rotation {n : Index} (h₁ : n 1 = 0) (h₂ : n 2 = 0) :
    quarterRotation n = n := by
  funext i
  fin_cases i <;> simp [h₁,h₂]

theorem quarterScrew_sectorTwo_support {s : ℝ} {u : CellL2}
    (h : quarterScrewValue s u = screwSectorCharacter 4 s 2 • u) :
    ∀ n, ¬ allowedSectorTwoMode n → mFourierCoeff u n = 0 := by
  intro n hn
  by_contra he
  have h₁ : n 1 = 0 := by
    by_contra h₁
    exact hn fun h' => False.elim (h₁ h')
  have h₂ : n 2 = 0 := by
    by_contra h₂
    exact hn fun _ h' => False.elim (h₂ h')
  have hh := congrArg (fun u : CellL2 => mFourierCoeff u n) h
  have hs (c : ℂ) : mFourierCoeff (c • u) n = c * mFourierCoeff u n := by
    rw [← coefficientCLM_apply,map_smul,coefficientCLM_apply,smul_eq_mul]
  rw [quarterScrewValue_coeff,transverseConstant_rotation h₁ h₂,hs] at hh
  have hχ := mul_right_cancel₀ he hh
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hχ
  have hi := congrArg Complex.im hm
  norm_num [screwSectorCharacter,Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
    Complex.intCast_re, Complex.intCast_im, div_eq_mul_inv] at hi
  have hp : (Real.pi / 2) * ((n 0 : ℝ) - 2 - 4*(m : ℝ)) = 0 := by
    linear_combination hi
  have hz : (n 0 : ℝ) - 2 - 4*(m : ℝ) = 0 :=
    (mul_eq_zero.mp hp).resolve_left (by positivity)
  have hzi : n 0 - 2 - 4*m = 0 := by exact_mod_cast hz
  exact hn (fun _ _ => by omega)

theorem energy_ge_five_pi_sq_of_quarterScrew_sectorTwo {A : Field}
    (hA : BoundedField A) (hell : RealElliptic A 1) {E : ℝ}
    (u : FormVector axialHalfPhase) (hu : u.val ≠ 0)
    (hsector : quarterScrewValue Real.pi u.val = screwSectorCharacter 4 Real.pi 2 • u.val)
    (hweak : ∀ v, weakForm A v u = (E : ℂ) * inner ℂ v.val u.val) :
    5*Real.pi^2 ≤ E :=
  energy_ge_five_pi_sq_of_sectorTwo_support hA hell u hu
    (quarterScrew_sectorTwo_support hsector) hweak

end PeriodicAcoustic.Class574
