import PeriodicAcoustic.TransverseShear
import PeriodicAcoustic.ConstantIncrementGenericity

/-! Volume-preserving transverse shears transport affine material perturbations
at the same quasi-momentum and energy. In particular the pullback of an
integer rank-one increment may vary throughout the transverse torus. -/

noncomputable section
open MeasureTheory Set UnitAddTorus
open scoped ContDiff Matrix BigOperators InnerProductSpace
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

/-- Pull back a physical conductivity under the map subtracting ψ from
the first coordinate. Its inverse Jacobian is the positive shear matrix. -/
def shearPullbackField (ψ : Cell → ℝ) (C : Field) : Field := fun x =>
  let S : Matrix (Fin 3) (Fin 3) ℝ := displacementMatrix (shearDisplacement ψ) x
  S * fieldMatrix C (displacementMap (shearDisplacement (-ψ)) x) * Sᵀ

private theorem shearFrame_zero : shearFrame 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shearFrame]

theorem shearMatrix_inverse {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (x : Cell) :
    fieldMatrix (displacementMatrix (shearDisplacement (-ψ))) x *
      fieldMatrix (displacementMatrix (shearDisplacement ψ)) x = 1 := by
  have hn : TransverseFunction (-ψ) := fun y z h => congrArg Neg.neg (hp y z h)
  have hd (j : Fin 3) : realCoordinateDeriv j (-ψ) x = -realCoordinateDeriv j ψ x := deriv.neg
  simp only [fieldMatrix, shearMatrix hn, shearMatrix hp, hd, shearFrame_mul, neg_add_cancel, shearFrame_zero]

theorem shear_sum_congruence (D M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (D*M*Dᵀ) i j = ∑ p, ∑ r, D i p * M p r * D j r := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem shearPullbackField_entry (ψ : Cell → ℝ) (C : Field) (x : Cell) (i j : Fin 3) :
    shearPullbackField ψ C x i j = ∑ l,∑ m, displacementMatrix (shearDisplacement ψ) x i l *
      C (displacementMap (shearDisplacement (-ψ)) x) l m * displacementMatrix (shearDisplacement ψ) x j m :=
  shear_sum_congruence (displacementMatrix (shearDisplacement ψ) x)
    (C (displacementMap (shearDisplacement (-ψ)) x)) i j

theorem shearPullbackField_present_iff {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (C : Field) (k : Phase) (E : ℝ) :
    Present (shearPullbackField ψ C) k E ↔ Present C k E := by
  let χ := shearDisplacement (-ψ)
  let ξ := shearDisplacement ψ
  have hn : TransverseFunction (-ψ) := fun y z h => congrArg Neg.neg (hp y z h)
  have hχ : SmoothDisplacement χ := smooth_shearDisplacement hψ.neg
  have hξ : SmoothDisplacement ξ := smooth_shearDisplacement hψ
  have htrans (x : Cell) (i j : Fin 3) : displacementJacobian χ x * C (displacementMap χ x) i j =
      ∑ p, ∑ r, displacementMatrix χ x i p * shearPullbackField ψ C x p r * displacementMatrix χ x j r := by
    rw [show displacementJacobian χ x=1 from shearJacobian hn x, one_mul,
      ← shear_sum_congruence (displacementMatrix χ x) (shearPullbackField ψ C x) i j]
    let D := fieldMatrix (displacementMatrix χ) x
    let S := fieldMatrix (displacementMatrix ξ) x
    let M := fieldMatrix C (displacementMap χ x)
    change M i j = (D*(S*M*Sᵀ)*Dᵀ) i j
    have he : D*(S*M*Sᵀ)*Dᵀ = (D*S)*M*(D*S)ᵀ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    rw [he, show D*S=1 from shearMatrix_inverse hp x]; simp
  obtain ⟨hρ, ht⟩ := smooth_displacement_present_iff_weighted χ ξ hχ hξ
    (shearLift_leftInverse hp) (shearLift_rightInverse hp) _ C htrans
  have hI (u : CellL2) : potentialOperator (displacementJacobian ξ) hρ u = u := by
    apply Lp.ext
    filter_upwards [potentialOperator_ae (displacementJacobian ξ) hρ u] with x hx
    simpa only [show displacementJacobian ξ x = 1 from shearJacobian hp x, Complex.ofReal_one, one_mul] using hx
  rw [ht E k]
  unfold PresentWithPotential Present
  simp only [smul_apply, hI, inner_smul_right, Complex.ofReal_zero,
    zero_mul, neg_mul, ← sub_eq_add_neg, sub_eq_zero]

theorem shearPullbackField_affine (ψ : Cell → ℝ) (C K : Field) (s : ℝ) :
    shearPullbackField ψ (affineField C K s) = affineField (shearPullbackField ψ C) (shearPullbackField ψ K) s := by
  funext x i j
  simp only [shearPullbackField_entry, affineField, mul_add, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro m _
  ring

/-- The smooth shear sends a constant vector v to the variable vector
(v₀+ψ₁v₁+ψ₂v₂,v₁,v₂). -/
def shearVector (ψ : Cell → ℝ) (v : Phase) (x : Cell) : Phase :=
  fieldMatrix (displacementMatrix (shearDisplacement ψ)) x *ᵥ v

theorem shearVector_components {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (v : Phase) (x : Cell) :
    shearVector ψ v x =
      ![v 0+realCoordinateDeriv 1 ψ x*v 1+realCoordinateDeriv 2 ψ x*v 2,v 1,v 2] := by
  funext i; fin_cases i <;>
    simp [shearVector, fieldMatrix,shearMatrix hp,shearFrame,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

def shearRankOne (ψ : Cell → ℝ) (v : Phase) : Field :=
  fun x i j => shearVector ψ v x i * shearVector ψ v x j

theorem shearPullbackField_rankOne (ψ : Cell → ℝ) (v : Phase) :
    shearPullbackField ψ (fun _ i j => v i*v j) = shearRankOne ψ v := by
  funext x i j
  rw [shearPullbackField_entry]
  simp only [shearRankOne,shearVector,fieldMatrix,Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro m _
  ring

/-- A nonzero integer marking determines a rank-one increment with a
countable set of exceptional material parameters, over the transformed
base's entire uniformly elliptic domain. -/
theorem shearRankOne_flat_parameters_countable {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (C : Field) (hC : BoundedField C)
    (hs : ∀ x i j,C x i j = C x j i) (d : Index) (hd : ∃ j, d j ≠ 0) :
    {s ∈ constantAdjustmentDomain C (fun i j => (d i:ℝ)*(d j:ℝ)) (fun _ _ => mul_comm _ _) |
      ¬ NoFlatOn (affineField (shearPullbackField ψ C) (shearRankOne ψ (fun j => (d j:ℝ))) s) univ}.Countable := by
  let v : Phase := fun i => (d i:ℝ)
  let K := fun i j => v i * v j
  have hK (i j) : K i j = K j i := mul_comm _ _
  have hfac (w : Phase) : (∑ i, ∑ j, K i j * (w i * w j)) = (∑ j, (d j:ℝ)*w j)^2 := by
    simp only [pow_two,Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro m _
    dsimp [K,v]; ring
  have h := integerFactorAdjustment_flat_parameters_countable (ι := Unit) C hC hs K hK (fun _ => d)
    ⟨(),hd⟩ (fun t => (t ())^2) hfac 1 zero_lt_one (by intro t; simp)
  apply h.mono
  rintro s ⟨hs₀,hbad⟩
  refine ⟨hs₀, fun hgood => hbad (fun E hE => ?_)⟩
  obtain ⟨k,hk⟩ := hgood E hE
  refine ⟨k,fun hP => hk ((shearPullbackField_present_iff hp hψ _ k E).mp ?_)⟩
  rw [shearPullbackField_affine]
  rw [show (constantTensor K hK).field = fun _ i j => v i*v j from
    funext fun x => funext fun i => funext fun j => constantTensor_field K hK x i j]
  rwa [shearPullbackField_rankOne]

end PeriodicAcoustic
