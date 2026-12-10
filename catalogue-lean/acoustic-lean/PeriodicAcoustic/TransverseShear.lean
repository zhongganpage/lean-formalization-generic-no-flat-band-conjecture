import PeriodicAcoustic.CoordinateScalarConductivity
import PeriodicAcoustic.ObliqueMetric

/-! Removal of the exact part of a transverse shear on the three-torus.
The formulas use entirely real coordinate changes. -/

noncomputable section
open MeasureTheory UnitAddTorus Filter
open scoped BigOperators ContDiff Matrix
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

/-- A function depends only on the second and third coordinates. -/
def TransverseFunction {X : Type*} (f : Cell → X) : Prop :=
  ∀ x y, (∀ j : Fin 3, j ≠ 0 → x j = y j) → f x = f y

def shearDisplacement (ψ : Cell → ℝ) (i : Fin 3) : Cell → ℝ := if i=0 then ψ else 0

theorem smooth_shearDisplacement {ψ : Cell → ℝ} (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    SmoothDisplacement (shearDisplacement ψ) := by
  intro i; by_cases hi : i=0
  · simpa only [shearDisplacement,hi,ite_true] using hψ
  · simp only [shearDisplacement,hi,ite_false]
    exact contDiff_const (c := (0:ℝ))

theorem transverse_shear_eq {X : Type*} {g : Cell → X} (hg : TransverseFunction g)
    (ψ : Cell → ℝ) (x : Cell) : g (displacementMap (shearDisplacement ψ) x) = g x := by
  apply hg; intro j hj
  simp [displacementMap,shearDisplacement,torusProjection,hj]

theorem shearLift_leftInverse {ψ : Cell → ℝ} (hp : TransverseFunction ψ) :
    Function.LeftInverse (displacementLift (shearDisplacement ψ)) (displacementLift (shearDisplacement (-ψ))) := by
  intro y; funext i
  have hh := transverse_shear_eq hp (-ψ) (torusProjection y)
  rw [← displacementLift_descends] at hh
  by_cases hi : i=0
  · simp only [displacementLift,shearDisplacement,hi,ite_true,Pi.neg_apply] at hh ⊢
    rw [hh]; ring
  · simp [displacementLift,shearDisplacement,hi]

theorem shearLift_rightInverse {ψ : Cell → ℝ} (hp : TransverseFunction ψ) :
    Function.RightInverse (displacementLift (shearDisplacement ψ)) (displacementLift (shearDisplacement (-ψ))) := by
  have hn : TransverseFunction (-ψ) := fun x y h => congrArg Neg.neg (hp x y h)
  intro y
  simpa only [neg_neg] using shearLift_leftInverse hn y

theorem shearMap_leftInverse {ψ : Cell → ℝ} (hp : TransverseFunction ψ) :
    Function.LeftInverse (displacementMap (shearDisplacement ψ)) (displacementMap (shearDisplacement (-ψ))) := by
  intro x; obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,← displacementLift_descends,shearLift_leftInverse hp]

theorem shearMap_rightInverse {ψ : Cell → ℝ} (hp : TransverseFunction ψ) :
    Function.RightInverse (displacementMap (shearDisplacement ψ)) (displacementMap (shearDisplacement (-ψ))) := by
  intro x; obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,← displacementLift_descends,shearLift_rightInverse hp]

theorem transverse_firstDerivative {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (x : Cell) :
    realCoordinateDeriv 0 ψ x = 0 := by
  have he : (fun t : ℝ => ψ (x + coordinateShift 0 t)) = fun _ => ψ x := by
    funext t; apply hp; intro j hj
    simp [coordinateShift,Pi.single_eq_of_ne hj]
  simp [realCoordinateDeriv,he]

/-- Unit triangular shear carrying a transverse covector (p,q). -/
def shearFrame (p q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1,p,q;0,1,0;0,0,1]

theorem shearMatrix {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (x : Cell) :
    displacementMatrix (shearDisplacement ψ) x =
      shearFrame (realCoordinateDeriv 1 ψ x) (realCoordinateDeriv 2 ψ x) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [displacementMatrix,shearDisplacement,shearFrame,transverse_firstDerivative hp,
      show ∀ j, realCoordinateDeriv j (0 : Cell→ℝ) x = 0 by intro j; simp [realCoordinateDeriv]]

theorem shearJacobian {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (x : Cell) :
    displacementJacobian (shearDisplacement ψ) x = 1 := by
  simp [displacementJacobian,shearMatrix hp,Matrix.det_fin_three,shearFrame]

theorem shearFrame_mul (p q r s : ℝ) : shearFrame p q * shearFrame r s = shearFrame (p+r) (q+s) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three,shearFrame,add_comm]

abbrev fieldMatrix (B : Field) (x : Cell) : Matrix (Fin 3) (Fin 3) ℝ := B x

/-- The transverse block B becomes the mixed tensor S B Sᵀ.
For B=diag(b,C), its blocks are b+θᵀCθ, θᵀC, Cθ, and C. -/
def shearedTensor (B : Field) (p q : Cell → ℝ) : Field :=
  fun x => (shearFrame (p x) (q x) * fieldMatrix B x) * (shearFrame (p x) (q x))ᵀ

def shearCovector (p q : ℝ) : Phase := ![1,-p,-q]

/-- A constant shear of the unmixed block satisfies the oblique Thomas
criterion with covector (1,−p,−q) and original longitudinal weight B₁₁. -/
theorem constantShear_oblique (B : Field) (p q : ℝ) (hB : TransverseFunction B)
    (hm : ∀ x i, i ≠ 0 → B x i 0 = 0) :
    AxialOblique (shearedTensor B (fun _=>p) (fun _=>q)) B (shearCovector p q) := by
  constructor
  · apply axiallyInvariant_of_independent
    intro x y he
    exact congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => shearFrame p q * X * (shearFrame p q)ᵀ) (hB x y he)
  · rfl
  · intro x i; fin_cases i <;>
      simp only [shearedTensor,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three] <;>
      simp [fieldMatrix,shearCovector,shearFrame,
        hm x 1 (by decide),hm x 2 (by decide)] <;> ring

theorem smooth_inverse_shear_factor {f ψ : Cell → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    ContDiff ℝ ∞ ((f ∘ displacementMap (shearDisplacement ψ)) ∘ torusProjection) := by
  exact hf.comp (smooth_shearDisplacement hψ).lift

theorem shear_principal_transform (ψ f : Cell → ℝ) (B : Field) (p q : ℝ)
    (hp : TransverseFunction ψ) (hB : TransverseFunction B) (x : Cell) (i j : Fin 3) :
    displacementJacobian (shearDisplacement (-ψ)) x *
      (shearedTensor B (fun _ => p) (fun _ => q) (displacementMap (shearDisplacement (-ψ)) x) i j *
        (f (displacementMap (shearDisplacement ψ) (displacementMap (shearDisplacement (-ψ)) x)))^2) =
      ∑ l,∑ m, displacementMatrix (shearDisplacement (-ψ)) x i l *
        (shearedTensor B (fun y => p+realCoordinateDeriv 1 ψ y)
          (fun y => q+realCoordinateDeriv 2 ψ y) x l m * f x^2) *
        displacementMatrix (shearDisplacement (-ψ)) x j m := by
  have hneg : TransverseFunction (-ψ) := fun y z h => congrArg Neg.neg (hp y z h)
  have hd (j : Fin 3) : realCoordinateDeriv j (-ψ) x = -realCoordinateDeriv j ψ x := deriv.neg
  let g := realCoordinateDeriv 1 ψ x
  let h := realCoordinateDeriv 2 ψ x
  let D := shearFrame (-g) (-h)
  let S := shearFrame (p+g) (q+h)
  let T := shearFrame p q
  have hDS : D*S=T := by simp [D,S,T,shearFrame_mul]
  have hmat : D*(S*fieldMatrix B x*Sᵀ)*Dᵀ = T*fieldMatrix B x*Tᵀ := calc
    _ = ((D*S)*fieldMatrix B x)*(D*S)ᵀ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = _ := by rw [hDS]
  rw [shearJacobian hneg,one_mul,shearMap_leftInverse hp,shearMatrix hneg,hd,hd]
  simp only [shearedTensor,fieldMatrix,transverse_shear_eq hB]
  change (T*fieldMatrix B x*Tᵀ) i j * f x^2 =
    ∑ l,∑ m, D i l * ((S*fieldMatrix B x*Sᵀ) l m * f x^2) * D j m
  rw [← hmat]
  generalize S*fieldMatrix B x*Sᵀ = X
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro m _
  ring

end PeriodicAcoustic
