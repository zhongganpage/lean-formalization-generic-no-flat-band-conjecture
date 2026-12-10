import PeriodicAcoustic.R030MagneticProjector
import PeriodicAcoustic.R030LiteralMagneticFourier

/-! The finite coefficients of the cleared two-channel differential product. -/

noncomputable section

namespace PeriodicAcoustic.Remark030

abbrev Trigonometric := ↥trigonometricAlgebra

def trigonometricTexture (i : Fin 3) : Trigonometric :=
  ⟨fun p => (texture p.1 p.2 i : ℂ), by
    fin_cases i
    · exact trigonometricAlgebra_sin_first
    · exact trigonometricAlgebra_sin_second
    · change (fun p : Position =>
        ((1 + Real.cos (2*Real.pi*p.1) + Real.cos (2*Real.pi*p.2) : ℝ) : ℂ)) ∈
        trigonometricAlgebra
      simp only [Complex.ofReal_add, Complex.ofReal_one]
      exact trigonometricAlgebra.add_mem
        (trigonometricAlgebra.add_mem trigonometricAlgebra.one_mem trigonometricAlgebra_cos_first)
        trigonometricAlgebra_cos_second⟩

def trigonometricDerivative (j : Fin 2) (f : Trigonometric) : Trigonometric :=
  ⟨fun p => deriv (fun t => f.val (coordinateSlice j p t)) (coordinateValue j p),
    trigonometricAlgebra_coordinateDerivative j _ f.property⟩

def trigonometricTextureNormSq : Trigonometric :=
  trigonometricTexture 0 ^ 2 + trigonometricTexture 1 ^ 2 + trigonometricTexture 2 ^ 2

theorem trigonometricTextureNormSq_apply (p : Position) :
    trigonometricTextureNormSq.val p = (textureNormSq p.1 p.2 : ℂ) := by
  change (texture p.1 p.2 0 : ℂ)^2 + (texture p.1 p.2 1 : ℂ)^2 +
    (texture p.1 p.2 2 : ℂ)^2 = _
  simp only [textureNormSq, Complex.ofReal_add, Complex.ofReal_pow]

def textureCrossDerivative (j : Fin 2) : Fin 3 → Trigonometric :=
  let a := trigonometricTexture
  let b := fun i => trigonometricDerivative j (a i)
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

def connectionNumerator (j : Fin 2) : Matrix (Fin 2) (Fin 2) Trigonometric :=
  let c := textureCrossDerivative j
  let I := algebraMap ℂ Trigonometric Complex.I
  (Complex.I / 2) • !![c 2, c 0-I*c 1; c 0+I*c 1, -c 2]

theorem connectionNumerator_apply (j : Fin 2) (p : Position) :
    (fun i l => (connectionNumerator j i l).val p : MagneticMatrix) =
    (Complex.I/2) • pauli ((textureCrossDerivative j 0).val p)
      ((textureCrossDerivative j 1).val p) ((textureCrossDerivative j 2).val p) := by
  ext i l
  fin_cases i <;> fin_cases l <;> rfl

abbrev TrigonometricMatrix := Matrix (Fin 2) (Fin 2) Trigonometric

def scalarMagneticWeight : TrigonometricMatrix :=
  trigonometricTextureNormSq • (1 : TrigonometricMatrix)

def phaseNumerator (sign : ℂ) (k : Fin 2 → ℂ) : TrigonometricMatrix :=
  (-Complex.I) • (connectionNumerator 0 + (sign * Complex.I) • connectionNumerator 1) +
    (k 0 + sign * Complex.I * k 1) • scalarMagneticWeight

def minusCoefficientDerivative (M : TrigonometricMatrix) : TrigonometricMatrix :=
  fun i l => (-Complex.I) • (trigonometricDerivative 0 (M i l) -
    Complex.I • trigonometricDerivative 1 (M i l))

def clearedMagneticCoefficient (k : Fin 2 → ℂ) : Fin 4 → TrigonometricMatrix :=
  let q := scalarMagneticWeight
  let Nplus := phaseNumerator 1 k
  let Nminus := phaseNumerator (-1) k
  ![q^2, minusCoefficientDerivative (q^2)+q*Nminus, q*Nplus,
    minusCoefficientDerivative (q*Nplus)+Nminus*Nplus]

/-- All four matrix coefficients in the cleared differential product have
finite Fourier support, with the actual two Bloch phases in the factors. -/
theorem cleared_magnetic_coefficients_finite_fourier (k : Fin 2 → ℂ) (j : Fin 4)
    (i l : Fin 2) :
    ∃ a : Lattice →₀ ℂ, ∀ p,
      (clearedMagneticCoefficient k j i l).val p = ∑ n ∈ a.support, a n * character n p :=
  trigonometricAlgebra_expansion _ (clearedMagneticCoefficient k j i l).property

end PeriodicAcoustic.Remark030
