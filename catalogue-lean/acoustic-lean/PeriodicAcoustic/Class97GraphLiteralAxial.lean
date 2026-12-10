import PeriodicAcoustic.Class97GraphExampleDerivative
import PeriodicAcoustic.Class37AxialSliceFourier

/-! The actual first axial Fourier coefficient of the literal graph tensor. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped Matrix BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class97

open Class37 Class43
open private transverse_realCoordinateDeriv from PeriodicAcoustic.Class97GraphFourier

/-- The literal scalar h on each transverse circle. -/
def graphLiteralProfile (t : UnitAddCircle) : ℝ :=
  3 + (fourier 1 t).re / 10 + ((fourier 1 t)^2).im / 10

private def graphCosOne (t : UnitAddCircle) : ℝ := (fourier 1 t).re

private def graphSeedDiagonal : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3,3,4]

/-- The literal seed has independent transverse profiles and a common
first axial harmonic in all three diagonal entries. -/
def graphLiteralSeed (x : Cell) : Matrix (Fin 3) (Fin 3) ℝ :=
  (graphLiteralProfile (x 1) * graphLiteralProfile (x 2)) •
    (graphSeedDiagonal + graphCosOne (x 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

/-- Class 97's original graph symmetrization at M=3. -/
def graphLiteralField (r : ℝ) : Field :=
  graphSymmetrize (argumentHalfGraph (oneGraphPolynomial r))
    (fun x => (‖oneGraphPolynomial r x‖^2)^3) graphLiteralSeed

private theorem oneGraphPolynomial_transverse (r : ℝ) : TransverseFunction (oneGraphPolynomial r) :=
  smallGraphPolynomial_transverse _ _

private theorem graphCosOne_eq (t : UnitAddCircle) :
    (graphCosOne t : ℂ) = (fourier 1 t + fourier (-1) t) / 2 := by
  rw [graphCosOne, Complex.re_eq_add_conj, fourier_neg]

private theorem graphCosOne_reflected (t g : UnitAddCircle) :
    (graphCosOne (-t+g) : ℂ) =
      (fourier (-1) t * fourier 1 g + fourier 1 t * (fourier 1 g)⁻¹) / 2 := by
  have hInv : fourier (-1) g = (fourier 1 g)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← fourier_add]
    norm_num
  have hAdd (n : ℤ) (u v : UnitAddCircle) : fourier n (u+v) = fourier n u * fourier n v := by
    simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  have hNeg (n : ℤ) (u : UnitAddCircle) : fourier n (-u) = fourier (-n) u := by
    simp only [fourier_apply, smul_neg, neg_smul]
  rw [graphCosOne_eq, hAdd, hAdd, hNeg, hNeg, neg_neg, hInv]

local instance graphLiteralUnitLength : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private theorem fourierCoeff_three (a b c : ℂ) (n : ℤ) :
    fourierCoeff (fun t : UnitAddCircle => a * fourier 0 t + b * fourier 1 t + c * fourier (-1) t) n =
      a * Pi.single (M := fun _ : ℤ => ℂ) 0 1 n + b * Pi.single (M := fun _ : ℤ => ℂ) 1 1 n +
        c * Pi.single (M := fun _ : ℤ => ℂ) (-1) 1 n := by
  let f : UnitAddCircle → ℂ := fun t => a * fourier 0 t
  let g : UnitAddCircle → ℂ := fun t => b * fourier 1 t
  let h : UnitAddCircle → ℂ := fun t => c * fourier (-1) t
  have hf : Integrable f AddCircle.haarAddCircle :=
    (continuous_const.mul (fourier 0).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace f)
  have hg : Integrable g AddCircle.haarAddCircle :=
    (continuous_const.mul (fourier 1).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace g)
  have hh : Integrable h AddCircle.haarAddCircle :=
    (continuous_const.mul (fourier (-1)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace h)
  change fourierCoeff (f + g + h) n = _
  rw [fourierCoeff.add (hf.add hg) hh, fourierCoeff.add hf hg]
  simp only [Pi.add_apply, f, g, h, fourierCoeff.const_mul, fourierCoeff_fourier]

/-- All axial coefficients follow from the physical graph Jacobian on the
actual slice, with the three surviving axial indices explicit. -/
theorem graphLiteralAxialSlice_coefficients (r : ℝ) (y : TransverseCell) (i j : Fin 3) (n : ℤ) :
    let x₀ := axialCirclePoint 0 y
    let P := oneGraphPolynomial r
    let ψ := argumentHalfGraph P
    let Q := ‖P x₀‖^2
    let f := graphLiteralProfile (y 0) * graphLiteralProfile (y 1)
    let J := graphJacobian ψ x₀
    let H := fourier 1 ((2 * ψ x₀ : ℝ) : UnitAddCircle)
    let D := graphSeedDiagonal
    let I : Matrix (Fin 3) (Fin 3) ℝ := 1
    let a := ((Q^3*f : ℝ) : ℂ) * ((D + J*D*Jᵀ) i j : ℂ)
    let u := ((Q^3*f : ℝ) : ℂ) * (I i j : ℂ)
    let v := ((Q^3*f : ℝ) : ℂ) * ((J*Jᵀ) i j : ℂ)
    axialSliceFourierCoeff (fun x => graphLiteralField r x i j) y n =
      a * Pi.single (M := fun _ : ℤ => ℂ) 0 1 n +
        (u/2+v/2*H⁻¹) * Pi.single (M := fun _ : ℤ => ℂ) 1 1 n +
        (u/2+v/2*H) * Pi.single (M := fun _ : ℤ => ℂ) (-1) 1 n := by
  intro x₀ P ψ Q f J H D I a u v
  let g := ((2 * ψ x₀ : ℝ) : UnitAddCircle)
  have hP : TransverseFunction P := oneGraphPolynomial_transverse r
  have hψ : TransverseFunction ψ := argumentHalfGraph_transverse hP
  have hQ : TransverseFunction (fun x => (‖P x‖^2)^3) :=
    fun x y h => congrArg (fun z : ℂ => (‖z‖^2)^3) (hP x y h)
  have hg : TransverseFunction (fun x => 2*ψ x) :=
    fun x y h => congrArg (fun a : ℝ => 2*a) (hψ x y h)
  let e := (Q^3*f : ℝ)
  have hMatrix (t : UnitAddCircle) :
      graphLiteralField r (axialCirclePoint t y) =
        e • (D + J*D*Jᵀ + graphCosOne t • I + graphCosOne (-t+g) • (J*Jᵀ)) := by
    let x := axialCirclePoint t y
    have hxy (k : Fin 3) (hk : k ≠ 0) : x k = x₀ k := by
      refine Fin.cases ?_ (fun a => ?_) k hk
      · intro h
        exact False.elim (h rfl)
      · intro _
        rfl
    have hJ : graphJacobian ψ x = J := by
      change graphJacobian ψ x = graphJacobian ψ x₀
      unfold graphJacobian
      rw [transverse_realCoordinateDeriv hg 1 x x₀ hxy,
        transverse_realCoordinateDeriv hg 2 x x₀ hxy]
    have hAxial : graphMirror ψ x 0 = -t+g := by
      rw [graphMirror_axial hψ, hψ x x₀ hxy]
      rfl
    have hSeed : graphLiteralSeed x = f • (D + graphCosOne t • I) := rfl
    have hMirror : graphLiteralSeed (graphMirror ψ x) = f • (D + graphCosOne (-t+g) • I) := by
      unfold graphLiteralSeed
      rw [graphMirror_transverse ψ x (j := 1) (by decide),
        graphMirror_transverse ψ x (j := 2) (by decide), hAxial]
      rfl
    have hSum : graphLiteralField r x = (‖P x‖^2)^3 •
        (graphLiteralSeed x + fieldMatrix (graphReflectTensor ψ graphLiteralSeed) x) := by
      ext k l
      exact graphSymmetrize_eq_seed_plus_reflected hψ hQ graphLiteralSeed x k l
    change graphLiteralField r x = _
    rw [hSum, hP x x₀ hxy, show ‖P x₀‖^2 = Q from rfl,
      show fieldMatrix (graphReflectTensor ψ graphLiteralSeed) x = graphJacobian ψ x *
        graphLiteralSeed (graphMirror ψ x) * (graphJacobian ψ x)ᵀ from
        graphReflectTensor_jacobian hψ graphLiteralSeed x,
      hJ, hSeed, hMirror]
    have hI : J * I = J := Matrix.mul_one J
    ext k l
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      smul_add, smul_smul, hI, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e]
    ring
  have hEntry (t : UnitAddCircle) : (graphLiteralField r (axialCirclePoint t y) i j : ℂ) =
      a * fourier 0 t + (u/2+v/2*H⁻¹) * fourier 1 t +
        (u/2+v/2*H) * fourier (-1) t := by
    rw [hMatrix t]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add]
    rw [graphCosOne_reflected, graphCosOne_eq]
    simp only [fourier_zero, a, u, v, e, H, g, Matrix.add_apply, Complex.ofReal_add]
    ring
  unfold axialSliceFourierCoeff
  simp_rw [hEntry, fourierCoeff_three]

theorem graphLiteralAxialSlice_positive (r : ℝ) (y : TransverseCell) (i j : Fin 3) :
    let x₀ := axialCirclePoint 0 y
    let P := oneGraphPolynomial r
    let ψ := argumentHalfGraph P
    let Q := ‖P x₀‖^2
    let f := graphLiteralProfile (y 0) * graphLiteralProfile (y 1)
    let J := graphJacobian ψ x₀
    let H := fourier 1 ((2 * ψ x₀ : ℝ) : UnitAddCircle)
    axialSliceFourierCoeff (fun x => graphLiteralField r x i j) y 1 =
      ((Q^3*f/2 : ℝ) : ℂ) *
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) i j : ℝ) : ℂ) +
      ((Q^3*f/2 : ℝ) : ℂ) * H⁻¹ * ((J * Jᵀ) i j : ℂ) := by
  rw [graphLiteralAxialSlice_coefficients]
  simp only [Pi.single_apply, show (1 : ℤ) ≠ 0 by decide, show (1 : ℤ) ≠ -1 by decide,
    ite_false, ite_true,
    mul_zero, zero_add, add_zero, mul_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- The exact mean matrix in the physical axial variable. -/
theorem graphLiteralAxialSlice_zero (r : ℝ) (y : TransverseCell) (i j : Fin 3) :
    let x₀ := axialCirclePoint 0 y
    let P := oneGraphPolynomial r
    let ψ := argumentHalfGraph P
    let Q := ‖P x₀‖^2
    let f := graphLiteralProfile (y 0) * graphLiteralProfile (y 1)
    let J := graphJacobian ψ x₀
    axialSliceFourierCoeff (fun x => graphLiteralField r x i j) y 0 =
      ((Q^3*f : ℝ) : ℂ) * ((graphSeedDiagonal + J*graphSeedDiagonal*Jᵀ) i j : ℂ) := by
  rw [graphLiteralAxialSlice_coefficients]
  norm_num [Pi.single_apply]

theorem graphLiteralAxialSlice_zero_other (r : ℝ) (y : TransverseCell) (i j : Fin 3) (n : ℤ)
    (h₀ : n ≠ 0) (h₁ : n ≠ 1) (hNeg : n ≠ -1) :
    axialSliceFourierCoeff (fun x => graphLiteralField r x i j) y n = 0 := by
  rw [graphLiteralAxialSlice_coefficients]
  simp [h₀, h₁, hNeg]

/-- Transverse diagonal means used to test the two affine reflections. -/
theorem graphLiteralAxialSlice_transverse_means (r : ℝ) (y : TransverseCell) :
    let x₀ := axialCirclePoint 0 y
    let Q := ‖oneGraphPolynomial r x₀‖^2
    let f := graphLiteralProfile (y 0) * graphLiteralProfile (y 1)
    axialSliceFourierCoeff (fun x => graphLiteralField r x 1 1) y 0 = ((6*Q^3*f : ℝ) : ℂ) ∧
      axialSliceFourierCoeff (fun x => graphLiteralField r x 2 2) y 0 = ((8*Q^3*f : ℝ) : ℂ) := by
  intro x₀ Q f
  let J := graphJacobian (argumentHalfGraph (oneGraphPolynomial r)) x₀
  let D := graphSeedDiagonal
  have hD₁ : D 1 1 = 3 := by
    norm_num [D, graphSeedDiagonal, Matrix.diagonal_apply]
  have hD₂ : D 2 2 = 4 := by
    norm_num [D, graphSeedDiagonal, Matrix.diagonal_apply, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  have hJ₁ (j : Fin 3) : J 1 j = if j = 1 then 1 else 0 := by
    fin_cases j <;> simp [J, graphJacobian, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hJ₂ (j : Fin 3) : J 2 j = if j = 2 then 1 else 0 := by
    fin_cases j <;> simp [J, graphJacobian, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h₁ : (J*D*Jᵀ) 1 1 = 3 := by
    rw [shear_sum_congruence]
    norm_num [Fin.sum_univ_three, hJ₁, hD₁]
  have h₂ : (J*D*Jᵀ) 2 2 = 4 := by
    rw [shear_sum_congruence]
    norm_num [Fin.sum_univ_three, hJ₂, hD₂]
  constructor
  · rw [graphLiteralAxialSlice_zero]
    change ((Q^3*f : ℝ) : ℂ) * ((D+J*D*Jᵀ) 1 1 : ℂ) = ((6*Q^3*f : ℝ) : ℂ)
    rw [Matrix.add_apply, hD₁, h₁]
    push_cast
    ring
  · rw [graphLiteralAxialSlice_zero]
    change ((Q^3*f : ℝ) : ℂ) * ((D+J*D*Jᵀ) 2 2 : ℂ) = ((8*Q^3*f : ℝ) : ℂ)
    rw [Matrix.add_apply, hD₂, h₂]
    push_cast
    ring

end PeriodicAcoustic.Class97
