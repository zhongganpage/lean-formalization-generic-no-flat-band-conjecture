import PeriodicAcoustic.TransverseShear
import PeriodicAcoustic.ObliqueCoordinateConductivity

/-! Closed transverse mixed forms: a constant covector plus an exact
periodic transverse differential, with an arbitrary positive smooth
scalar factor. -/

noncomputable section
open MeasureTheory UnitAddTorus Filter
open scoped BigOperators Matrix ContDiff
namespace PeriodicAcoustic

private theorem quadratic (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Phase) :
    ∑ i,∑ j, M i j*(v i*v j) = v ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

private theorem constantShear_elliptic (B : Field) (a : ℝ) (ha : 0<a) (hB : RealElliptic B a) (p q : ℝ) :
    ∃ a' > 0, RealElliptic (shearedTensor B (fun _=>p) (fun _=>q)) a' := by
  let S := shearFrame p q
  let R := shearFrame (-p) (-q)
  have hSR : S*R=1 := by
    rw [show S*R=shearFrame (p + -p) (q + -q) from shearFrame_mul _ _ _ _]
    ext i j; fin_cases i <;> fin_cases j <;> simp [shearFrame]
  let c := 1 + ∑ i,∑ j, (Rᵀ i j)^2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨a/c,div_pos ha hc,fun x v => ?_⟩
  let w := Sᵀ *ᵥ v
  have hw : Rᵀ *ᵥ w = v := by
    change Rᵀ *ᵥ (Sᵀ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,hSR,Matrix.transpose_one,Matrix.one_mulVec]
  have hnorm : ∑ i, v i^2 ≤ c*∑ i, w i^2 := by
    calc
      _ = ∑ i, (Rᵀ *ᵥ w) i^2 := by rw [hw]
      _ ≤ (∑ i,∑ j, (Rᵀ i j)^2)*∑ i, w i^2 := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Rᵀ i) w
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hq : v ⬝ᵥ ((S*fieldMatrix B x*Sᵀ) *ᵥ v) = w ⬝ᵥ (fieldMatrix B x *ᵥ w) := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
  change a/c * _ ≤ ∑ i,∑ j, (S*fieldMatrix B x*Sᵀ) i j*(v i*v j)
  rw [quadratic,hq,← quadratic]
  calc
    _ ≤ (a/c)*(c*∑ i,w i^2) := mul_le_mul_of_nonneg_left hnorm (div_nonneg ha.le hc.le)
    _ = a*(∑ i,w i^2) := by field_simp
    _ ≤ _ := hB x w

private theorem constantShear_smooth (B : Field) (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j:ℂ)))
    (p q : ℝ) (i j : Fin 3) : SmoothPeriodicScalar (fun x => (shearedTensor B (fun _=>p) (fun _=>q) x i j:ℂ)) := by
  unfold SmoothPeriodicScalar at *
  simp only [Function.comp_def,shearedTensor,Matrix.mul_apply,Matrix.transpose_apply,Complex.ofReal_sum,Complex.ofReal_mul]
  fun_prop (disch := exact hB _ _)

/-- The full closed-mixed-form part of Class 06. The transverse block is
given as a symmetric unmixed B=diag(b,C); the angles p,q are arbitrary real
numbers. The source coefficient and coordinate change are explicit. -/
theorem closedTransverseMixed_omitted_in_open
    (B : Field) (ht : TransverseFunction B) (hB : ∀ i j, SmoothPeriodicScalar (fun x => (B x i j:ℂ)))
    (hsym : ∀ x i j, B x i j = B x j i) (hzero : ∀ x i, i ≠ 0 → B x i 0 = 0)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic B a)
    (ψ f : Cell → ℝ) (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (hf : ContDiff ℝ ∞ (f ∘ torusProjection))
    (hpos : ∀ x, 0 < f x) (p q E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present (fun x i j => shearedTensor B (fun y => p+realCoordinateDeriv 1 ψ y)
      (fun y => q+realCoordinateDeriv 2 ψ y) x i j * f x^2) k E := by
  let T := shearedTensor B (fun _=>p) (fun _=>q)
  have hT : ∀ x i j, T x i j = T x j i := by
    intro x i j
    have hBx : (fieldMatrix B x)ᵀ=fieldMatrix B x := Matrix.ext fun i j => hsym x j i
    have he : (T x : Matrix (Fin 3) (Fin 3) ℝ)ᵀ=T x := by simp [T,shearedTensor,Matrix.transpose_mul,hBx,Matrix.mul_assoc]
    exact (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) he).symm
  obtain ⟨a',ha',hell'⟩ := constantShear_elliptic B a ha hell p q
  have hob := constantShear_oblique B p q ht hzero
  exact obliqueMetric_scalar_in_smooth_coordinates_omitted_in_open (shearDisplacement (-ψ)) (shearDisplacement ψ)
    (smooth_shearDisplacement hψ.neg) (smooth_shearDisplacement hψ) (shearLift_leftInverse hp) (shearLift_rightInverse hp)
    T (constantShear_smooth B hB p q) hT _ hob.normalized hob.invariant
    (fun x i hi => by simpa only [hi,ite_false] using hob.column x i) a' ha' hell'
    (f ∘ displacementMap (shearDisplacement ψ)) (smooth_inverse_shear_factor hf hψ) (fun x => hpos _)
    _ (shear_principal_transform ψ f B p q hp ht) E U ho hne

end PeriodicAcoustic
