import PeriodicAcoustic.Class97GraphLiteralFullCoefficient
import PeriodicAcoustic.Class97GraphLiteralMeanTable

/-! Exact zero-axial Fourier support and mean of the literal graph field. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped Matrix BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class97

open Class37 Class43
open private graphSeedDiagonal from PeriodicAcoustic.Class97GraphLiteralAxial
open private graphVertexEntry from PeriodicAcoustic.Class97GraphHullPolynomial
open private transverseFourier_doubleSum graphTransverseCharacter from
  PeriodicAcoustic.Class97GraphLiteralFullCoefficient

/-- The actual mean slice is the zero-axial Laurent table. -/
theorem graphLiteralAxialSlice_zero_fourier_series (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    (y : TransverseCell) (i j : Fin 3) :
    axialSliceFourierCoeff (fun x => graphLiteralField r x i j) y 0 =
      ∑ k ∈ Finset.Icc (-5 : ℤ) 5, ∑ l ∈ Finset.Icc (-2 : ℤ) 2,
        graphZeroFullAngularCoeff (r : ℂ) k l i j * (fourier 1 (y 0))^k * (fourier 1 (y 1))^l := by
  let x₀ := axialCirclePoint 0 y
  let ψ := argumentHalfGraph (oneGraphPolynomial r)
  let z := fourier 1 (y 0)
  let w := fourier 1 (y 1)
  let p := 1-(r : ℂ)*z
  let c := 1-(r : ℂ)*z⁻¹
  let Q := ‖oneGraphPolynomial r x₀‖^2
  let f := graphLiteralProfile (y 0) * graphLiteralProfile (y 1)
  let J := graphJacobian ψ x₀
  let Jc := graphVertexJacobian + ((1-(r : ℂ)^2)/(p*c)) • graphVertexEntry
  let D := graphSeedDiagonal
  obtain ⟨hz, hw, hp, hc, hq, _, hj, hₐ⟩ := graphLiteralSlice_complexChart r hrSmall y
  have hQ : (Q : ℂ) = p*c := hq
  have hJ : J.map Complex.ofRealHom = Jc := hj
  have hf : (f : ℂ) = graphAngularValue z * graphAngularValue w := hₐ
  have hD : D.map Complex.ofRealHom = graphMeanDiagonal := rfl
  have hT : Jᵀ.map Complex.ofRealHom = (J.map Complex.ofRealHom)ᵀ := rfl
  have hM : (D + J*D*Jᵀ).map Complex.ofRealHom =
      graphMeanDiagonal + Jc*graphMeanDiagonal*Jcᵀ := by
    calc
      _ = D.map Complex.ofRealHom + (J*D*Jᵀ).map Complex.ofRealHom :=
        map_add (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+*
          Matrix (Fin 3) (Fin 3) ℂ) D (J*D*Jᵀ)
      _ = _ := by rw [Matrix.map_mul, Matrix.map_mul, hD, hT, hJ]
  have hEntry : ((D + J*D*Jᵀ) i j : ℂ) =
      (graphMeanDiagonal + Jc*graphMeanDiagonal*Jcᵀ) i j :=
    congrFun (congrFun hM i) j
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  change _ = ∑ k ∈ Finset.Icc (-5 : ℤ) 5, ∑ l ∈ Finset.Icc (-2 : ℤ) 2,
    graphZeroFullAngularCoeff (r : ℂ) k l i j * z^k * w^l
  rw [graphLiteralAxialSlice_zero, graphZeroFullAngularCoeff_eval hrC hz hw hp hc i j]
  change ((Q^3*f : ℝ) : ℂ) * ((D+J*D*Jᵀ) i j : ℂ) = (p*c)^3 *
    (graphAngularValue z * graphAngularValue w) * (graphMeanDiagonal + Jc*graphMeanDiagonal*Jcᵀ) i j
  rw [Complex.ofReal_mul, Complex.ofReal_pow, hQ, hf, hEntry]

/-- The actual three-dimensional zero-axial coefficient, with no
restriction on the two transverse indices. -/
theorem graphLiteralFourierCoeff_zero (r : ℝ) (hr : r ≠ 0) (hrSmall : |r|<1)
    (k l : ℤ) (i j : Fin 3) :
    mFourierCoeff (fun x : Cell => (graphLiteralField r x i j : ℂ))
      (Fin.cases 0 (![k,l] : Fin 2 → ℤ)) = graphZeroFullAngularCoeff (r : ℂ) k l i j := by
  let α (x : Cell) := graphLiteralField r x i j
  let b (k l : ℤ) := graphZeroFullAngularCoeff (r : ℂ) k l i j
  let m : Fin 2 → ℤ := ![k,l]
  let S := Finset.Icc (-5 : ℤ) 5
  let T := Finset.Icc (-2 : ℤ) 2
  change axialProfileCoeff α (Fin.cases 0 m) = b k l
  rw [← mFourierCoeff_axialSliceFourierCoeff α (graphLiteralField_continuous r hrSmall i j)]
  have hSlice : (fun y => axialSliceFourierCoeff α y 0) = fun y =>
      ∑ a ∈ S, ∑ c ∈ T, b a c * (fourier 1 (y 0))^a * (fourier 1 (y 1))^c := by
    funext y
    exact graphLiteralAxialSlice_zero_fourier_series r hr hrSmall y i j
  rw [hSlice]
  simp_rw [mul_assoc, graphTransverseCharacter]
  rw [transverseFourier_doubleSum]
  have hLabel (a c : ℤ) : (![a,c] : Fin 2 → ℤ) = m ↔ a=k ∧ c=l := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp_rw [hLabel]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single_of_mem k hk]
    · simp only [true_and, Finset.sum_ite_eq']
      by_cases hl : l ∈ T
      · simp only [hl, ite_true]
      · have hz : b k l = 0 := by
          apply congrFun (congrFun (graphZeroFullAngularCoeff_zero_outside hrC _) i) j
          simp only [T, Finset.mem_Icc] at hl
          omega
        simp only [hl, ite_false, hz]
    · intro a _ ha
      simp [ha]
  · have hz : b k l = 0 := by
      apply congrFun (congrFun (graphZeroFullAngularCoeff_zero_outside hrC _) i) j
      simp only [S, Finset.mem_Icc] at hk
      omega
    rw [hz]
    apply Finset.sum_eq_zero
    intro a ha
    have hne : a ≠ k := fun h => hk (h ▸ ha)
    simp [hne]

/-- Genuine zero-axial Fourier entries vanish outside the middle
cross-section of the source hull. -/
theorem graphLiteralFourierCoeff_zero_outside (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    (k l : ℤ) (i j : Fin 3)
    (h : (k < -5 ∨ 5 < k) ∨ (l < -2 ∨ 2 < l)) :
    mFourierCoeff (fun x : Cell => (graphLiteralField r x i j : ℂ))
      (Fin.cases 0 (![k,l] : Fin 2 → ℤ)) = 0 := by
  rw [graphLiteralFourierCoeff_zero r hr hrSmall,
    graphZeroFullAngularCoeff_zero_outside (Complex.ofReal_ne_zero.mpr hr) h]
  rfl

/-- Only the axial modes zero and plus or minus one may occur. -/
theorem graphLiteralFourierCoeff_zero_other (r : ℝ) (hrSmall : |r| < 1) (a : ℤ)
    (m : Fin 2 → ℤ) (i j : Fin 3) (h₀ : a ≠ 0) (h₁ : a ≠ 1) (hNeg : a ≠ -1) :
    mFourierCoeff (fun x : Cell => (graphLiteralField r x i j : ℂ)) (Fin.cases a m) = 0 := by
  let α (x : Cell) := graphLiteralField r x i j
  change axialProfileCoeff α (Fin.cases a m) = 0
  rw [← mFourierCoeff_axialSliceFourierCoeff α (graphLiteralField_continuous r hrSmall i j)]
  have he : (fun y => axialSliceFourierCoeff α y a) = fun _ => 0 := by
    funext y
    exact graphLiteralAxialSlice_zero_other r y i j a h₀ h₁ hNeg
  rw [he]
  simp [mFourierCoeff]

end PeriodicAcoustic.Class97
