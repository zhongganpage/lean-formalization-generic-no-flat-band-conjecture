import PeriodicAcoustic.Class11Geometry
import PeriodicAcoustic.CoordinateReflection
import PeriodicAcoustic.WholeSpaceLinearCovariance
import PeriodicAcoustic.SmoothScalarConductivity

/-! The literal Class 11 laboratory tensor and its reflected coefficient
in the unit marking of the doubled cover have the same flat energies. -/

noncomputable section

open UnitAddTorus
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Class11

/-- Invert the half-shear and measure the longitudinal coordinate in
units of the doubled period. -/
private def coverLinear : Phase ≃ₗ[ℝ] Phase where
  toFun x := ![x 0 / 2, x 1 - x 0 / 2, x 2]
  invFun x := ![2 * x 0, x 1 + x 0, x 2]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring
  left_inv x := by
    funext i
    fin_cases i
    all_goals simp
    all_goals ring
  right_inv x := by
    funext i
    fin_cases i
    all_goals simp

def coverChart : EuclideanLinearChart := coverLinear.toContinuousLinearEquiv

theorem coverChart_apply (x : Phase) : coverChart x = ![x 0 / 2, x 1 - x 0 / 2, x 2] := rfl

private def cosine (n : ℤ) (i : Fin 3) (x : Cell) : ℝ :=
  (fourier n (x i)).re

private theorem cosine_lift (n : ℤ) (i : Fin 3) (x : Phase) :
    cosine n i (torusProjection x) = Real.cos (2 * Real.pi * n * x i) := by
  simp only [cosine,torusProjection,fourier_coe_apply,Complex.ofReal_one,div_one]
  have h : ((2 : ℂ)*Real.pi*Complex.I*n*x i) = ((2*Real.pi*n*x i : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h,Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,zero_mul,
    sub_zero,add_zero]

/-- Tensor in the normalized longitudinal coordinate on the doubled cover. -/
def reflectedCoverField (ε δ c : ℝ) : Field := fun x =>
  !![1/4,0,0; 0,2 + ε * cosine 1 0 x * cosine 1 1 x,c;
    0,c,2 + δ * cosine 2 0 x * cosine 1 2 x]

theorem reflectedCoverField_bounded (ε δ c : ℝ) :
    BoundedField (reflectedCoverField ε δ c) := by
  apply continuous_boundedField
  have hc (n : ℤ) (i : Fin 3) : Continuous (cosine n i) :=
    Complex.continuous_re.comp ((fourier n).continuous.comp (continuous_apply i))
  intro i j
  fin_cases i <;> fin_cases j <;> simp [reflectedCoverField] <;> try exact continuous_const
  · exact continuous_const.add ((continuous_const.mul (hc 1 0)).mul (hc 1 1))
  · exact continuous_const.add ((continuous_const.mul (hc 2 0)).mul (hc 1 2))

theorem reflectedCoverField_lift (ε δ c : ℝ) (x : Phase) :
    reflectedCoverField ε δ c (torusProjection x) =
      !![1/4,0,0;
        0,2 + ε*Real.cos (2*Real.pi*x 0)*Real.cos (2*Real.pi*x 1),c;
        0,c,2 + δ*Real.cos (4*Real.pi*x 0)*Real.cos (2*Real.pi*x 2)] := by
  unfold reflectedCoverField
  simp only [cosine_lift,Int.cast_one,mul_one]
  rw [show 2*Real.pi*(↑(2:ℤ) : ℝ)*x 0 = 4*Real.pi*x 0 by push_cast; ring]

theorem reflectedCoverField_reflect (ε δ c : ℝ) :
    ReflectionInvariant 0 (reflectedCoverField ε δ c) := by
  intro x i j
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  have he : coordinateReflection 0 (torusProjection y) = torusProjection (coordinateReflection 0 y) := by
    funext k
    fin_cases k <;> simp [coordinateReflection,torusProjection]
  rw [he,reflectedCoverField_lift,reflectedCoverField_lift]
  fin_cases i <;> fin_cases j <;>
    simp [reflectionSign,coordinateReflection,mul_neg,Real.cos_neg]

theorem coverChart_conductivity (ε δ c : ℝ) :
    coverChart.ConductivityRelation (laboratoryTrigTensor ε δ c).field (reflectedCoverField ε δ c) := by
  intro x i j
  have h₁ := laboratoryTrigTensor_eq ε δ c x
  have h₂ := reflectedCoverField_lift ε δ c (coverChart x)
  change reflectedCoverField ε δ c (torusProjection (coverChart x)) i j =
    ∑ p, ∑ r, coverChart (coordinateUnit p) i *
      (laboratoryTrigTensor ε δ c).field (torusProjection x) p r * coverChart (coordinateUnit r) j
  rw [h₂]
  simp_rw [show ∀ p r, (laboratoryTrigTensor ε δ c).field (torusProjection x) p r =
    laboratoryTensor ε δ c x p r from fun p r => congrFun (congrFun h₁ p) r]
  have ht₁ : 2*Real.pi*(x 0/2) = Real.pi*x 0 := by ring
  have ht₂ : 4*Real.pi*(x 0/2) = 2*Real.pi*x 0 := by ring
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three,coverChart_apply,coordinateUnit,Pi.single_apply,laboratoryTensor,
      halfShearMatrix,movingTensor,Matrix.mul_apply,inverseHalfShear,ht₁,ht₂]
  all_goals norm_num

/-- The literal laboratory field and the reflected field in the marked
doubled cover have identical flat energies. -/
theorem flat_laboratory_iff_reflectedCover (ε δ c a b E : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hA : RealElliptic (laboratoryTrigTensor ε δ c).field a)
    (hB : RealElliptic (reflectedCoverField ε δ c) b) :
    Flat (laboratoryTrigTensor ε δ c).field E ↔ Flat (reflectedCoverField ε δ c) E :=
  EuclideanLinearChart.flat_iff_of_linear_cover (coverChart_conductivity ε δ c)
    (continuous_boundedField (laboratoryTrigTensor ε δ c).field_continuous)
    (reflectedCoverField_bounded ε δ c) a b ha hb hA hB E

theorem laboratoryField_elliptic (ε δ c : ℝ) (hε : |ε| ≤ 1/2) (hδ : |δ| ≤ 1/2)
    (hc : |c| ≤ 1/2) : RealElliptic (laboratoryTrigTensor ε δ c).field (1/2) := by
  intro x v
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  have h := laboratoryTrigTensor_eq ε δ c y
  simpa only [← h] using laboratoryTensor_quadraticFloor ε δ c hε hδ hc y v

theorem reflectedCoverField_elliptic (ε δ c : ℝ) (hε : |ε| ≤ 1/2) (hδ : |δ| ≤ 1/2)
    (hc : |c| ≤ 1/2) : RealElliptic (reflectedCoverField ε δ c) (1/4) := by
  intro x v
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1/2,1,1]
  have he : D * movingTensor ε δ c ![2*y 0,y 1,y 2] * D =
      reflectedCoverField ε δ c (torusProjection y) := by
    rw [reflectedCoverField_lift]
    have h₁ : Real.pi*(2*y 0) = 2*Real.pi*y 0 := by ring
    have h₂ : 2*Real.pi*(2*y 0) = 4*Real.pi*y 0 := by ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D,movingTensor,Matrix.mul_apply,Matrix.diagonal_apply,h₁,h₂]
    norm_num
  have h := normalizedMovingTensor_quadraticFloor ε δ c hε hδ hc ![2*y 0,y 1,y 2] v
  change _ ≤ ∑ i, ∑ j, (D * movingTensor ε δ c ![2*y 0,y 1,y 2] * D) i j * (v i * v j) at h
  rwa [he] at h

/-- For the explicit parameter box of uniformly elliptic Class 11
examples, every no-flat range established on the reflected doubled cover
also holds for the literal laboratory Fourier tensor. -/
theorem noFlatOn_laboratory_iff_reflectedCover (ε δ c : ℝ) (hε : |ε| ≤ 1/2) (hδ : |δ| ≤ 1/2)
    (hc : |c| ≤ 1/2) (I : Set ℝ) :
    NoFlatOn (laboratoryTrigTensor ε δ c).field I ↔ NoFlatOn (reflectedCoverField ε δ c) I := by
  refine (noFlatOn_iff_not_flat _ _).trans (Iff.trans ?_ (noFlatOn_iff_not_flat _ _).symm)
  refine forall_congr' fun E => forall_congr' fun _ => not_congr ?_
  exact flat_laboratory_iff_reflectedCover ε δ c (1/2) (1/4) E
    (by norm_num) (by norm_num) (laboratoryField_elliptic ε δ c hε hδ hc)
    (reflectedCoverField_elliptic ε δ c hε hδ hc)

end PeriodicAcoustic.Class11
