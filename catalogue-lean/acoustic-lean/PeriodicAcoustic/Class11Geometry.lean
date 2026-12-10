import PeriodicAcoustic.TorusJacobian
import PeriodicAcoustic.TrigTensor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! The explicit two-cell half-shear example in Class 11. Its laboratory
coefficient has four cosine modes. The time slices of its transverse
principal symbol already have a nonzero Poisson bracket at one point. -/

noncomputable section

open UnitAddTorus
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Class11

/-- The constant derivative of the map `(t,y,z) ↦ (t,y+t/2,z)`. -/
def halfShearMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1/2, 1, 0; 0, 0, 1]

def halfShear (x : Phase) : Phase := ![x 0, x 1 + x 0/2, x 2]

def inverseHalfShear (x : Phase) : Phase := ![x 0, x 1 - x 0/2, x 2]

theorem halfShear_eq_mulVec (x : Phase) : halfShear x = halfShearMatrix *ᵥ x := by
  funext i
  fin_cases i <;> simp [halfShear, halfShearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem halfShear_det : halfShearMatrix.det = 1 := by
  rw [Matrix.det_fin_three]
  change (1:ℝ)*1*1 - 1*0*0 - 0*(1/2)*1 + 0*0*0 + 0*(1/2)*0 - 0*1*0 = 1
  norm_num

theorem halfShear_inverse : Function.RightInverse inverseHalfShear halfShear := by
  intro x
  funext i
  fin_cases i <;> simp [halfShear, inverseHalfShear]

theorem inverseHalfShear_inverse : Function.LeftInverse inverseHalfShear halfShear := by
  intro x
  funext i
  fin_cases i <;> simp [halfShear, inverseHalfShear]

/-- Marking of the doubled cover by the lattice `2ℤ × ℤ × ℤ`. -/
def doubleAxialLattice (n : Index) : Phase := ![2*(n 0 : ℝ), (n 1 : ℝ), (n 2 : ℝ)]

def halfShearMarking : Index ≃+ Index where
  toFun n := ![n 0, n 1 + n 0, n 2]
  invFun n := ![n 0, n 1 - n 0, n 2]
  left_inv n := by funext i; fin_cases i <;> simp
  right_inv n := by funext i; fin_cases i <;> simp
  map_add' a b := by
    funext i
    fin_cases i <;> simp [Pi.add_apply]
    ring

theorem halfShear_doubleAxialLattice (n : Index) :
    halfShear (doubleAxialLattice n) = doubleAxialLattice (halfShearMarking n) := by
  funext i
  fin_cases i <;> simp [halfShear, doubleAxialLattice, halfShearMarking]

theorem halfShear_doubleAxialLattice_image :
    halfShear '' Set.range doubleAxialLattice = Set.range doubleAxialLattice := by
  have hcomp : halfShear ∘ doubleAxialLattice = doubleAxialLattice ∘ halfShearMarking :=
    funext halfShear_doubleAxialLattice
  rw [← Set.range_comp, hcomp]
  exact halfShearMarking.surjective.range_comp doubleAxialLattice

/-- A time-one translation in the moving coordinates induces a half-period
transverse translation, whereas two cells give a lattice translation. -/
theorem halfShear_return (x : Phase) (s : ℝ) :
    halfShear (x + ![s,0,0]) = halfShear x + ![s,s/2,0] := by
  funext i
  fin_cases i <;> simp [halfShear, Pi.add_apply]
  ring

/-- The literal tensor in the moving coordinates. -/
def movingTensor (ε δ c : ℝ) (x : Phase) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,0,0; 0,2 + ε * Real.cos (Real.pi*x 0)*Real.cos (2*Real.pi*x 1),c;
    0,c,2 + δ * Real.cos (2*Real.pi*x 0)*Real.cos (2*Real.pi*x 2)]

theorem movingTensor_doubleAxial_periodic (ε δ c : ℝ) (n : Index) (x : Phase) :
    movingTensor ε δ c (x + doubleAxialLattice n) = movingTensor ε δ c x := by
  have h₀ : Real.cos (Real.pi*(x + doubleAxialLattice n) 0) = Real.cos (Real.pi*x 0) := by
    change Real.cos (Real.pi*(x 0 + 2*(n 0 : ℝ))) = _
    rw [show Real.pi*(x 0 + 2*(n 0 : ℝ)) = Real.pi*x 0 + n 0*(2*Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  have h₀' : Real.cos (2*Real.pi*(x + doubleAxialLattice n) 0) = Real.cos (2*Real.pi*x 0) := by
    change Real.cos (2*Real.pi*(x 0 + 2*(n 0 : ℝ))) = _
    rw [show 2*Real.pi*(x 0 + 2*(n 0 : ℝ)) = 2*Real.pi*x 0 + ((2*n 0 : ℤ) : ℝ)*(2*Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have h₁ : Real.cos (2*Real.pi*(x + doubleAxialLattice n) 1) = Real.cos (2*Real.pi*x 1) := by
    change Real.cos (2*Real.pi*(x 1 + (n 1 : ℝ))) = _
    rw [show 2*Real.pi*(x 1 + (n 1 : ℝ)) = 2*Real.pi*x 1 + n 1*(2*Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  have h₂ : Real.cos (2*Real.pi*(x + doubleAxialLattice n) 2) = Real.cos (2*Real.pi*x 2) := by
    change Real.cos (2*Real.pi*(x 2 + (n 2 : ℝ))) = _
    rw [show 2*Real.pi*(x 2 + (n 2 : ℝ)) = 2*Real.pi*x 2 + n 2*(2*Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  unfold movingTensor
  rw [h₀, h₀', h₁, h₂]

def laboratoryTensor (ε δ c : ℝ) (x : Phase) : Matrix (Fin 3) (Fin 3) ℝ :=
  halfShearMatrix * movingTensor ε δ c (inverseHalfShear x) * halfShearMatrixᵀ

private theorem cosProduct (a b : ℝ) :
    Real.cos a * Real.cos b = (Real.cos (b+a) + Real.cos (b-a))/2 := by
  rw [Real.cos_add, Real.cos_sub]
  ring

/-- The pushforward is genuinely one-periodic in every laboratory
coordinate. The displayed cosines are its four Fourier modes. -/
theorem laboratoryTensor_eq (ε δ c : ℝ) (x : Phase) :
    laboratoryTensor ε δ c x =
      !![1, 1/2, 0;
        1/2, 9/4 + ε/2*(Real.cos (2*Real.pi*x 1) + Real.cos (2*Real.pi*(x 1-x 0))), c;
        0, c, 2 + δ/2*(Real.cos (2*Real.pi*(x 2+x 0)) + Real.cos (2*Real.pi*(x 2-x 0)))] := by
  have h1 : Real.cos (Real.pi*x 0)*Real.cos (2*Real.pi*(x 1-x 0/2)) =
      (Real.cos (2*Real.pi*x 1) + Real.cos (2*Real.pi*(x 1-x 0)))/2 := by
    rw [cosProduct, show 2*Real.pi*(x 1-x 0/2)+Real.pi*x 0 = 2*Real.pi*x 1 by ring,
      show 2*Real.pi*(x 1-x 0/2)-Real.pi*x 0 = 2*Real.pi*(x 1-x 0) by ring]
  have h2 : Real.cos (2*Real.pi*x 0)*Real.cos (2*Real.pi*x 2) =
      (Real.cos (2*Real.pi*(x 2+x 0)) + Real.cos (2*Real.pi*(x 2-x 0)))/2 := by
    rw [cosProduct, show 2*Real.pi*x 2+2*Real.pi*x 0 = 2*Real.pi*(x 2+x 0) by ring,
      show 2*Real.pi*x 2-2*Real.pi*x 0 = 2*Real.pi*(x 2-x 0) by ring]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laboratoryTensor, halfShearMatrix, movingTensor, inverseHalfShear,
      Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination ε * h1
  · linear_combination δ * h2

/-- The doubled-cell marking exhibits the reflection law for the moving tensor. -/
theorem movingTensor_axial_reflection (ε δ c : ℝ) (x : Phase) :
    movingTensor ε δ c ![-x 0,x 1,x 2] =
      Matrix.diagonal ![-1,1,1] * movingTensor ε δ c x * Matrix.diagonal ![-1,1,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [movingTensor, Matrix.mul_apply, Matrix.diagonal_apply, mul_neg, Real.cos_neg]

/-- The frequency representatives for the four conjugate pairs in the laboratory tensor. -/
def labFrequency : Fin 4 → Index :=
  ![![0,1,0], ![-1,1,0], ![1,0,1], ![-1,0,1]]

private def labFrequencyEmbedding : Fin 4 ↪ Index := ⟨labFrequency, by decide +kernel⟩

private def labBackground (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,1/2,0; 1/2,9/4,c; 0,c,2]

private def labWeight (ε δ : ℝ) (r : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  if r.val < 2 then !![0,0,0; 0,ε/4,0; 0,0,0]
  else !![0,0,0; 0,0,0; 0,0,δ/4]

private theorem labWeight_symm (ε δ : ℝ) (r : Fin 4) (i j : Fin 3) :
    labWeight ε δ r i j = labWeight ε δ r j i := by
  by_cases h : r.val < 2 <;> fin_cases i <;> fin_cases j <;> simp [labWeight, h]

private def labAmplitude (ε δ : ℝ) (q : Index) (i j : Fin 3) : ℂ :=
  if h : ∃ r, labFrequency r = q then (labWeight ε δ h.choose i j : ℂ) else 0

private theorem labAmplitude_frequency (ε δ : ℝ) (r : Fin 4) (i j : Fin 3) :
    labAmplitude ε δ (labFrequency r) i j = (labWeight ε δ r i j : ℂ) := by
  have h : ∃ s, labFrequency s = labFrequency r := ⟨r,rfl⟩
  exact (dite_eq_left h).trans (congrArg (fun s => (labWeight ε δ s i j : ℂ))
    (labFrequencyEmbedding.injective h.choose_spec))

/-- The exact periodic laboratory field, represented by the standard finite Fourier data. -/
def laboratoryTrigTensor (ε δ c : ℝ) : TrigTensor where
  frequencies := Finset.univ.map labFrequencyEmbedding
  background := labBackground c
  amplitude := labAmplitude ε δ
  background_symm i j := by
    fin_cases i <;> fin_cases j <;> rfl
  amplitude_symm q _ i j := by simp [labAmplitude, labWeight_symm]

private theorem character_re_lift (n : Index) (x : Phase) :
    (mFourier n (torusProjection x)).re =
      Real.cos (2*Real.pi*∑ i, (n i : ℝ)*x i) := by
  have hchar : mFourier n (torusProjection x) =
      Complex.exp (((2*Real.pi*∑ i, (n i : ℝ)*x i : ℝ) : ℂ) * Complex.I) := by
    simp only [mFourier, torusProjection, ContinuousMap.coe_mk, fourier_coe_apply]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hchar, Complex.exp_ofReal_mul_I_re]

private def labMode (x : Phase) (r : Fin 4) : ℝ :=
  ![Real.cos (2*Real.pi*x 1), Real.cos (2*Real.pi*(x 1-x 0)),
    Real.cos (2*Real.pi*(x 2+x 0)), Real.cos (2*Real.pi*(x 2-x 0))] r

private theorem labCharacter (x : Phase) (r : Fin 4) :
    (mFourier (labFrequency r) (torusProjection x)).re = labMode x r := by
  rw [character_re_lift]
  fin_cases r <;> simp [labFrequency, labMode, Fin.sum_univ_three]
  all_goals (congr 1; ring)

/-- Lifting the finite Fourier tensor to Euclidean coordinates gives exactly
the laboratory pushforward on the two-cell cover. -/
theorem laboratoryTrigTensor_eq (ε δ c : ℝ) (x : Phase) :
    (fun i j => (laboratoryTrigTensor ε δ c).field (torusProjection x) i j) =
      laboratoryTensor ε δ c x := by
  rw [laboratoryTensor_eq]
  ext i j
  simp only [TrigTensor.field, laboratoryTrigTensor, Finset.sum_map]
  change labBackground c i j +
    ∑ r : Fin 4, 2*(labAmplitude ε δ (labFrequency r) i j * mFourier (labFrequency r) (torusProjection x)).re = _
  simp only [labAmplitude_frequency, Complex.re_ofReal_mul, labCharacter]
  fin_cases i <;> fin_cases j <;> norm_num [labBackground, labWeight, Fin.sum_univ_succ, labMode]
  all_goals ring

/-- The laboratory pushforward has the original unit periods, not just the
periods of the doubled cover. -/
theorem laboratoryTensor_unit_periodic (ε δ c : ℝ) (n : Index) (x : Phase) :
    laboratoryTensor ε δ c (x + latticeEmbedding n) = laboratoryTensor ε δ c x := by
  rw [← laboratoryTrigTensor_eq, ← laboratoryTrigTensor_eq]
  have h : torusProjection (x + latticeEmbedding n) = torusProjection x := by
    funext i
    change ((x i + (n i : ℝ) : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
    rw [AddCircle.coe_add]
    have hi : (((n i : ℤ) : ℝ) : UnitAddCircle) = 0 :=
      AddCircle.coe_eq_zero_iff (1:ℝ) |>.2 ⟨n i,by simp⟩
    rw [hi, add_zero]
  rw [h]

private theorem cosineSum_lower (b a₁ a₂ : ℝ) (hb : |b| ≤ 1/2) :
    -(1/2 : ℝ) ≤ b/2*(Real.cos a₁ + Real.cos a₂) := by
  have hcos : |Real.cos a₁ + Real.cos a₂| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one a₁, Real.abs_cos_le_one a₂])
  have hb' : |b/2| ≤ 1/4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have habs : |b/2*(Real.cos a₁ + Real.cos a₂)| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul hb' hcos (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  exact (neg_le_neg habs).trans (neg_abs_le _)

private theorem cosineProduct_lower (b a₁ a₂ : ℝ) (hb : |b| ≤ 1/2) :
    -(1/2 : ℝ) ≤ b*Real.cos a₁*Real.cos a₂ := by
  have habs : |b*Real.cos a₁*Real.cos a₂| ≤ 1/2 := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul hb (Real.abs_cos_le_one a₁) (abs_nonneg _) (by norm_num)
    exact (mul_le_mul h (Real.abs_cos_le_one a₂) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  exact (neg_le_neg habs).trans (neg_abs_le _)

private theorem mixedEntry_lower (c r s : ℝ) (hc : |c| ≤ 1/2) :
    -(r^2+s^2)/2 ≤ 2*c*(r*s) := by
  have hr : |r| * |s| ≤ (r^2+s^2)/2 := by
    nlinarith only [sq_nonneg (|r| - |s|), sq_abs r, sq_abs s]
  have ha : |2*c*(r*s)| ≤ (r^2+s^2)/2 := by
    calc
      |2*c*(r*s)| = (2 * |c|)*(|r| * |s|) := by simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      _ ≤ |r| * |s| := by
        have h := mul_le_mul_of_nonneg_right (show 2 * |c| ≤ 1 by linarith)
          (mul_nonneg (abs_nonneg r) (abs_nonneg s))
        simpa only [one_mul] using h
      _ ≤ _ := hr
  simpa only [neg_div] using (neg_le_neg ha).trans (neg_abs_le _)

/-- An explicit uniform laboratory ellipticity floor for the indicated small parameters. -/
theorem laboratoryTensor_quadraticFloor (ε δ c : ℝ) (hε : |ε| ≤ 1/2) (hδ : |δ| ≤ 1/2)
    (hc : |c| ≤ 1/2) (x v : Phase) :
    (1/2 : ℝ) * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, laboratoryTensor ε δ c x i j * (v i * v j) := by
  let d₁ := ε/2*(Real.cos (2*Real.pi*x 1) + Real.cos (2*Real.pi*(x 1-x 0)))
  let d₂ := δ/2*(Real.cos (2*Real.pi*(x 2+x 0)) + Real.cos (2*Real.pi*(x 2-x 0)))
  have h₁ : -(1/2 : ℝ) ≤ d₁ := cosineSum_lower _ _ _ hε
  have h₂ : -(1/2 : ℝ) ≤ d₂ := cosineSum_lower _ _ _ hδ
  have hxy : -(v 0^2+v 1^2)/2 ≤ v 0*v 1 := by nlinarith only [sq_nonneg (v 0 + v 1)]
  have hyz := mixedEntry_lower c (v 1) (v 2) hc
  have he : ∑ i, ∑ j, laboratoryTensor ε δ c x i j * (v i * v j) =
      v 0^2 + v 0*v 1 + (9/4+d₁)*v 1^2 + 2*c*(v 1*v 2) + (2+d₂)*v 2^2 := by
    rw [laboratoryTensor_eq]
    simp [Fin.sum_univ_three, d₁, d₂]
    ring
  rw [he, Fin.sum_univ_three]
  nlinarith only [hxy,hyz, mul_le_mul_of_nonneg_right h₁ (sq_nonneg (v 1)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (v 2)), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- The moving coefficient in the unit marking after axial normalization has
the axial floor 1/4. The uniform bound holds at every Euclidean lift point. -/
theorem normalizedMovingTensor_quadraticFloor (ε δ c : ℝ) (hε : |ε| ≤ 1/2) (hδ : |δ| ≤ 1/2)
    (hc : |c| ≤ 1/2) (x v : Phase) :
    (1/4 : ℝ) * ∑ i, v i ^ 2 ≤
      ∑ i, ∑ j, (Matrix.diagonal ![(1/2:ℝ),1,1] * movingTensor ε δ c x *
        Matrix.diagonal ![(1/2:ℝ),1,1]) i j * (v i * v j) := by
  let d₁ := ε*Real.cos (Real.pi*x 0)*Real.cos (2*Real.pi*x 1)
  let d₂ := δ*Real.cos (2*Real.pi*x 0)*Real.cos (2*Real.pi*x 2)
  have h₁ : -(1/2 : ℝ) ≤ d₁ := cosineProduct_lower _ _ _ hε
  have h₂ : -(1/2 : ℝ) ≤ d₂ := cosineProduct_lower _ _ _ hδ
  have hyz := mixedEntry_lower c (v 1) (v 2) hc
  have he : ∑ i, ∑ j, (Matrix.diagonal ![(1/2:ℝ),1,1] * movingTensor ε δ c x *
      Matrix.diagonal ![(1/2:ℝ),1,1]) i j * (v i * v j) =
      (1/4)*v 0^2 + (2+d₁)*v 1^2 + 2*c*(v 1*v 2) + (2+d₂)*v 2^2 := by
    simp [Fin.sum_univ_three, movingTensor, d₁, d₂]
    ring
  rw [he, Fin.sum_univ_three]
  nlinarith only [hyz, mul_le_mul_of_nonneg_right h₁ (sq_nonneg (v 1)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (v 2)), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- Transverse symbol of the exact moving-frame coefficient at a time slice. -/
def transverseSymbol (ε δ c t y z ξ η : ℝ) : ℝ :=
  (2 + ε*Real.cos (Real.pi*t)*Real.cos (2*Real.pi*y))*ξ^2 +
    2*c*ξ*η + (2 + δ*Real.cos (2*Real.pi*t)*Real.cos (2*Real.pi*z))*η^2

/-- The canonical transverse Poisson bracket, with frequency derivative first. -/
def transversePoisson (p q : ℝ → ℝ → ℝ → ℝ → ℝ) (y z ξ η : ℝ) : ℝ :=
  deriv (fun r => p y z r η) ξ * deriv (fun r => q r z ξ η) y -
    deriv (fun r => p r z ξ η) y * deriv (fun r => q y z r η) ξ +
  (deriv (fun r => p y z ξ r) η * deriv (fun r => q y r ξ η) z -
    deriv (fun r => p y r ξ η) z * deriv (fun r => q y z ξ r) η)

private theorem scaledCosDeriv (a x : ℝ) :
    HasDerivAt (fun r : ℝ => Real.cos (a*r)) (-Real.sin (a*x)*a) x := by
  have h : HasDerivAt (fun r : ℝ => a*r) a x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul a
  have hc := (Real.hasDerivAt_cos (a*x)).comp x h
  change HasDerivAt (fun r : ℝ => Real.cos (a*r)) _ x at hc
  exact hc

/-- The two exact time slices have a nonzero canonical Poisson bracket when
the first modulation is nonzero. The mixed entry is arbitrary in the calculation. -/
theorem transversePoisson_zero_half (ε δ c : ℝ) :
    transversePoisson (transverseSymbol ε δ c 0) (transverseSymbol ε δ c (1/2))
      (1/4) 0 1 0 = 8*Real.pi*ε := by
  have hpY : deriv (fun r => transverseSymbol ε δ c 0 r 0 1 0) (1/4) =
      -2*Real.pi*ε := by
    simp only [transverseSymbol, mul_zero, Real.cos_zero, mul_one, one_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hd := ((scaledCosDeriv (2*Real.pi) (1/4)).const_mul ε).const_add 2
    rw [hd.deriv, show 2*Real.pi*(1/4) = Real.pi/2 by ring, Real.sin_pi_div_two]
    ring
  have hqY : deriv (fun r => transverseSymbol ε δ c (1/2) r 0 1 0) (1/4) = 0 := by
    simp only [transverseSymbol, show Real.pi*(1/2) = Real.pi/2 by ring, Real.cos_pi_div_two,
      mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow, mul_one]
    exact deriv_const _ _
  have hpZ : deriv (fun r => transverseSymbol ε δ c 0 (1/4) r 1 0) 0 = 0 := by
    simp [transverseSymbol]
  have hqZ : deriv (fun r => transverseSymbol ε δ c (1/2) (1/4) r 1 0) 0 = 0 := by
    simp [transverseSymbol]
  have hqXi : deriv (fun r => transverseSymbol ε δ c (1/2) (1/4) 0 r 0) 1 = 4 := by
    simp only [transverseSymbol, show Real.pi*(1/2) = Real.pi/2 by ring, Real.cos_pi_div_two,
      mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    convert (((hasDerivAt_id (1 : ℝ)).pow 2).const_mul 2).deriv using 1 <;> norm_num
  unfold transversePoisson
  rw [hpY,hqY,hpZ,hqZ,hqXi]
  ring

theorem transversePoisson_zero_half_ne_zero {ε : ℝ} (hε : ε ≠ 0) (δ c : ℝ) :
    transversePoisson (transverseSymbol ε δ c 0) (transverseSymbol ε δ c (1/2))
      (1/4) 0 1 0 ≠ 0 := by
  rw [transversePoisson_zero_half]
  exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hε

end PeriodicAcoustic.Class11
