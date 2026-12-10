import PeriodicAcoustic.CoordinateReflection
import PeriodicAcoustic.PhysicalShearAdjustment

/-! Symmetrization across a periodic graph, using the half-height shear.
The reflected fibre relation is exact. The all-energy exclusion uses the
separate theorem for the straight reflection. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped ContDiff BigOperators

namespace PeriodicAcoustic.Class97

/-- Push the seed through the ordinary axial reflection. -/
def axialReflectTensor (A : Field) : Field :=
  fun x i j => reflectionSign 0 i * A (coordinateReflection 0 x) i j * reflectionSign 0 j

private theorem reflectionSign_mul_self (i : Fin 3) : reflectionSign 0 i * reflectionSign 0 i = 1 := by
  by_cases hi : i = 0 <;> simp [reflectionSign,hi]

theorem axialReflectTensor_elliptic {A : Field} {a : ℝ} (hA : RealElliptic A a) :
    RealElliptic (axialReflectTensor A) a := by
  intro x z
  let w : Phase := fun i => reflectionSign 0 i * z i
  have hw : (∑ i, w i ^ 2) = ∑ i, z i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [w,mul_pow,show reflectionSign 0 i ^ 2 = 1 by
      rw [pow_two,reflectionSign_mul_self],one_mul]
  have he := hA (coordinateReflection 0 x) w
  rw [hw] at he
  refine he.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [w,axialReflectTensor]
  ring

/-- Ordinary coordinate symmetrization with any transverse scalar. -/
def axialSymmetrize (Q : Cell → ℝ) (A : Field) : Field :=
  fun x i j => Q x * (A x i j + axialReflectTensor A x i j)

theorem axialSymmetrize_reflectionInvariant {Q : Cell → ℝ} (hQ : TransverseFunction Q) (A : Field) :
    ReflectionInvariant 0 (axialSymmetrize Q A) := by
  intro x i j
  have hq := hQ (coordinateReflection 0 x) x (fun l hl => by simp [coordinateReflection,hl])
  simp only [axialSymmetrize,axialReflectTensor,coordinateReflection_involutive 0 x,hq]
  calc
    _ = Q x * ((reflectionSign 0 i * A x i j * reflectionSign 0 j) + A (coordinateReflection 0 x) i j) := by ring
    _ = _ := by
      have hi := reflectionSign_mul_self i
      have hj := reflectionSign_mul_self j
      linear_combination -(Q x * A (coordinateReflection 0 x) i j * reflectionSign 0 j ^ 2) * hi -
        (Q x * A (coordinateReflection 0 x) i j) * hj

theorem axialSymmetrize_elliptic {Q : Cell → ℝ} {A : Field} {a q : ℝ}
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hQ : ∀ x, q ≤ Q x) (hA : RealElliptic A a) :
    RealElliptic (axialSymmetrize Q A) (2*q*a) := by
  intro x z
  have hnon : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (z i))
  have hadd := add_le_add (hA x z) (axialReflectTensor_elliptic hA x z)
  have hsum : (∑ i, ∑ j, axialSymmetrize Q A x i j * (z i * z j)) =
      Q x * ((∑ i, ∑ j, A x i j * (z i * z j)) +
        (∑ i, ∑ j, axialReflectTensor A x i j * (z i * z j))) := by
    simp only [axialSymmetrize,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  calc
    _ = q * (a * (∑ i, z i^2) + a * (∑ i, z i^2)) := by ring
    _ ≤ Q x * (a * (∑ i, z i^2) + a * (∑ i, z i^2)) :=
      mul_le_mul_of_nonneg_right (hQ x) (add_nonneg (mul_nonneg ha hnon) (mul_nonneg ha hnon))
    _ ≤ _ := mul_le_mul_of_nonneg_left hadd (hq.trans (hQ x))

/-- The nonlinear reflection is the conjugate of the ordinary reflection
by the shear with half the graph height. -/
def graphMirror (ψ : Cell → ℝ) (x : Cell) : Cell :=
  displacementMap (shearDisplacement ψ)
    (coordinateReflection 0 (displacementMap (shearDisplacement (-ψ)) x))

theorem graphMirror_transverse (ψ : Cell → ℝ) (x : Cell) {j : Fin 3} (hj : j ≠ 0) :
    graphMirror ψ x j = x j := by
  simp [graphMirror,displacementMap,shearDisplacement,coordinateReflection,torusProjection,hj]

theorem graphMirror_axial {ψ : Cell → ℝ} (hψ : TransverseFunction ψ) (x : Cell) :
    graphMirror ψ x 0 = -x 0 + ((2 * ψ x : ℝ) : UnitAddCircle) := by
  let y := coordinateReflection 0 (displacementMap (shearDisplacement (-ψ)) x)
  have he : ψ y = ψ x := hψ y x (fun j hj => by
    simp [y,displacementMap,shearDisplacement,coordinateReflection,torusProjection,hj])
  change displacementMap (shearDisplacement ψ) y 0 = _
  simp only [displacementMap,Pi.add_apply,torusProjection,shearDisplacement,ite_true,he]
  change -(x 0 + ((-ψ x : ℝ) : UnitAddCircle)) + (ψ x : UnitAddCircle) = _
  rw [AddCircle.coe_neg,neg_add,neg_neg,two_mul,AddCircle.coe_add]
  abel

theorem graphMirror_involutive {ψ : Cell → ℝ} (hψ : TransverseFunction ψ) :
    Function.Involutive (graphMirror ψ) := by
  intro x
  unfold graphMirror
  rw [shearMap_rightInverse hψ,coordinateReflection_involutive 0,shearMap_leftInverse hψ]

/-- Starting with any seed in the physical coordinates, symmetrize in
the straight frame and return to the original nonlinear graph. -/
def graphSymmetrize (ψ Q : Cell → ℝ) (A : Field) : Field :=
  shearPullbackField ψ (axialSymmetrize Q (shearPullbackField (-ψ) A))

/-- The curved reflection acts on seed tensors by pullback to the straight
frame, reflection, and return to the physical frame. -/
def graphReflectTensor (ψ : Cell → ℝ) (A : Field) : Field :=
  shearPullbackField ψ (axialReflectTensor (shearPullbackField (-ψ) A))

theorem graphSymmetrize_eq_seed_plus_reflected {ψ Q : Cell → ℝ} (hψ : TransverseFunction ψ)
    (hQ : TransverseFunction Q) (A : Field) (x : Cell) (i j : Fin 3) :
    graphSymmetrize ψ Q A x i j = Q x * (A x i j + graphReflectTensor ψ A x i j) := by
  let C := shearPullbackField (-ψ) A
  have h₁ : shearPullbackField ψ C x i j = A x i j := by
    rw [show C = shearPullbackField (-ψ) A from rfl,shearPullbackField_inverse hψ A]
  rw [← h₁]
  simp only [graphSymmetrize,graphReflectTensor,shearPullbackField_entry,axialSymmetrize,
    transverse_shear_eq hQ,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro r _
  simp only [C,shearPullbackField_entry]
  ring

theorem graphSymmetrize_elliptic {ψ Q : Cell → ℝ} (hψ : TransverseFunction ψ)
    (hs : ContDiff ℝ ∞ (ψ ∘ torusProjection)) {A : Field} {a q : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hQ : ∀ x, q ≤ Q x) (hA : RealElliptic A a) :
    ∃ b > 0, RealElliptic (graphSymmetrize ψ Q A) b := by
  have hneg : TransverseFunction (-ψ) := fun y z h => congrArg Neg.neg (hψ y z h)
  obtain ⟨b,hb,hbA⟩ := shearPullbackField_elliptic hneg hs.neg ha hA
  exact shearPullbackField_elliptic hψ hs (show 0 < 2*q*b by positivity)
    (axialSymmetrize_elliptic hb.le hq.le hQ hbA)

/-- The resulting tensor has the reflected Bloch fibre relation even
when its original physical entries have no ordinary coordinate parity. -/
theorem graphSymmetrize_reflected_fibres {ψ Q : Cell → ℝ} (hψ : TransverseFunction ψ)
    (hs : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (hQ : TransverseFunction Q)
    (A : Field) (k : Phase) (E : ℝ) :
    Present (graphSymmetrize ψ Q A) k E ↔ Present (graphSymmetrize ψ Q A) (coordinateReflection 0 k) E := by
  unfold graphSymmetrize
  rw [shearPullbackField_present_iff hψ hs,shearPullbackField_present_iff hψ hs]
  exact (present_reflection_iff (axialSymmetrize_reflectionInvariant hQ (shearPullbackField (-ψ) A)) _ _).symm

end PeriodicAcoustic.Class97
