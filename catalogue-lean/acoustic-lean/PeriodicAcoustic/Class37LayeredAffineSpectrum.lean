import PeriodicAcoustic.Class37LayeredCompression
import PeriodicAcoustic.Class37FiniteEigenvalueOrder

/-! The ordered finite sections of a diagonal plus a bounded affine
operator. The form on retained coefficients is computed in its actual
Euclidean norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

namespace PeriodicAcoustic.Class37

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (b : HilbertBasis ι ℂ H) (S : Finset ι)

/-- Synthesis of a finite coefficient vector in the physical Hilbert space. -/
def compressionSynthesis (z : EuclideanSpace ℂ S) : H := ∑ i : S, z i • b i

private theorem inner_compressionSynthesis (z : EuclideanSpace ℂ S) (u : H) :
    inner ℂ (compressionSynthesis b S z) u =
      ∑ i : S, (starRingEnd ℂ) (z i)*b.repr u i := by
  simp only [compressionSynthesis,sum_inner,inner_smul_left,HilbertBasis.repr_apply_apply]

private theorem compressionSynthesis_repr (z : EuclideanSpace ℂ S) (i : S) :
    b.repr (compressionSynthesis b S z) i = z i := by
  have h := b.orthonormal.comp ((↑) : S → ι) Subtype.val_injective
  simpa only [HilbertBasis.repr_apply_apply,Function.comp_def,compressionSynthesis]
    using h.inner_right_fintype z i

private theorem compressionSynthesis_norm (z : EuclideanSpace ℂ S) :
    ‖compressionSynthesis b S z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [@norm_sq_eq_re_inner ℂ,@norm_sq_eq_re_inner ℂ,inner_compressionSynthesis]
  simp only [compressionSynthesis_repr,PiLp.inner_apply,RCLike.inner_apply']

private theorem compression_apply (d : ι → ℝ) (W : H →L[ℂ] H)
    (z : EuclideanSpace ℂ S) (i : S) :
    diagonalPlusBoundedCompression b S d W z i =
      (d i : ℂ)*z i + b.repr (W (compressionSynthesis b S z)) i := rfl

private theorem re_star_mul_real_mul (a : ℝ) (z : ℂ) :
    ((starRingEnd ℂ) z*((a : ℂ)*z)).re = a*‖z‖^2 := by
  rw [mul_left_comm,mul_comm ((starRingEnd ℂ) z) z,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul,Complex.ofReal_re]

/-- The normalized compression form is the retained diagonal form plus
the same bounded-operator form on the physical synthesis. -/
theorem re_inner_diagonalPlusBoundedCompression
    (d : ι → ℝ) (W : H →L[ℂ] H) (z : EuclideanSpace ℂ S) :
    (inner ℂ z (diagonalPlusBoundedCompression b S d W z)).re =
      (∑ i : S, d i*‖z i‖^2) +
        (inner ℂ (compressionSynthesis b S z) (W (compressionSynthesis b S z))).re := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',compression_apply,mul_add,Finset.sum_add_distrib,
    Complex.add_re,Complex.re_sum,re_star_mul_real_mul,inner_compressionSynthesis]

private theorem abs_re_inner_map_le (W : H →L[ℂ] H) (u : H) :
    |(inner ℂ u (W u)).re| ≤ ‖W‖*‖u‖^2 := by
  calc
    _ ≤ ‖inner ℂ u (W u)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖u‖*‖W u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖*(‖W‖*‖u‖) := mul_le_mul_of_nonneg_left (W.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

private theorem abs_compression_form_diff_le
    (d e : ι → ℝ) (W Z : H →L[ℂ] H) (z : EuclideanSpace ℂ S) :
    |(inner ℂ z (diagonalPlusBoundedCompression b S e Z z)).re -
      (inner ℂ z (diagonalPlusBoundedCompression b S d W z)).re| ≤
      ((∑ i : S, |e i-d i|)+‖Z-W‖)*‖z‖^2 := by
  let u := compressionSynthesis b S z
  have hu : ‖u‖ = ‖z‖ := compressionSynthesis_norm b S z
  have heq : (inner ℂ z (diagonalPlusBoundedCompression b S e Z z)).re -
      (inner ℂ z (diagonalPlusBoundedCompression b S d W z)).re =
      (∑ i : S, (e i-d i)*‖z i‖^2)+(inner ℂ u ((Z-W) u)).re := by
    rw [re_inner_diagonalPlusBoundedCompression,re_inner_diagonalPlusBoundedCompression]
    simp only [sub_mul,Finset.sum_sub_distrib,sub_apply,inner_sub_right,Complex.sub_re,u]
    ring
  rw [heq]
  have hcoeff (i : S) : ‖z i‖^2 ≤ ‖z‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_univ i)
  have hs : |∑ i : S, (e i-d i)*‖z i‖^2| ≤ (∑ i : S, |e i-d i|)*‖z‖^2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖z i‖)]
    exact mul_le_mul_of_nonneg_left (hcoeff i) (abs_nonneg _)
  have hw := abs_re_inner_map_le (Z-W) u
  rw [hu] at hw
  exact (abs_add_le _ _).trans ((add_le_add hs hw).trans_eq (add_mul ..).symm)

/-- The ordered eigenvalues of the finite section, with multiplicity. -/
def compressionEigenvalue (d : ι → ℝ) (W : H →L[ℂ] H) (hW : W.toLinearMap.IsSymmetric)
    (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ S))) : ℝ :=
  (diagonalPlusBoundedCompression_symmetric b S d W hW).eigenvalues rfl i

/-- Ordered eigenvalues are jointly controlled by a finite diagonal
difference and the operator-norm difference of the bounded part. -/
theorem abs_compressionEigenvalue_sub_le
    (d e : ι → ℝ) (W Z : H →L[ℂ] H) (hW : W.toLinearMap.IsSymmetric) (hZ : Z.toLinearMap.IsSymmetric)
    (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ S))) :
    |compressionEigenvalue b S e Z hZ i-compressionEigenvalue b S d W hW i| ≤
      (∑ j : S, |e j-d j|)+‖Z-W‖ := by
  let C := (∑ j : S, |e j-d j|)+‖Z-W‖
  let A := diagonalPlusBoundedCompression b S d W
  let B := diagonalPlusBoundedCompression b S e Z
  let hA := diagonalPlusBoundedCompression_symmetric b S d W hW
  let hB := diagonalPlusBoundedCompression_symmetric b S e Z hZ
  have hlo (z : EuclideanSpace ℂ S) : (inner ℂ z (A z)).re + (-C)*‖z‖^2 ≤ (inner ℂ z (B z)).re := by
    have h := (abs_le.mp (abs_compression_form_diff_le b S d e W Z z)).1
    dsimp only [C,A,B]
    linarith
  have hhi (z : EuclideanSpace ℂ S) : (inner ℂ z (B z)).re + (-C)*‖z‖^2 ≤ (inner ℂ z (A z)).re := by
    have h := (abs_le.mp (abs_compression_form_diff_le b S d e W Z z)).2
    dsimp only [C,A,B]
    linarith
  have h₁ := eigenvalue_add_le_of_re_inner_le A B hA hB rfl (-C) hlo i
  have h₂ := eigenvalue_add_le_of_re_inner_le B A hB hA rfl (-C) hhi i
  change |hB.eigenvalues rfl i-hA.eigenvalues rfl i| ≤ C
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The ordered branches are continuous whenever the retained diagonal
entries and the bounded operator are continuous. -/
theorem continuous_compressionEigenvalue {X : Type*} [TopologicalSpace X]
    (d : X → ι → ℝ) (W : X → H →L[ℂ] H) (hW : ∀ x, (W x).toLinearMap.IsSymmetric)
    (hd : ∀ i : S, Continuous (fun x => d x i)) (hWc : Continuous W)
    (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ S))) :
    Continuous (fun x => compressionEigenvalue b S (d x) (W x) (hW x) j) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun y => (∑ i : S, |d y i-d x i|)+‖W y-W x‖) := by
    exact (continuous_finsetSum _ (fun i _ => ((hd i).sub continuous_const).abs)).add
      ((hWc.sub continuous_const).norm)
  have hh : Tendsto (fun y => (∑ i : S, |d y i-d x i|)+‖W y-W x‖) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self,abs_zero,Finset.sum_const_zero,norm_zero,add_zero]
      using (hc.continuousAt (x := x)).tendsto
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) hh
  rw [Real.dist_eq]
  exact abs_compressionEigenvalue_sub_le b S (d x) (d y) (W x) (W y) (hW x) (hW y) j

/-- Real affine perturbations of a symmetric bounded operator remain symmetric. -/
theorem symmetric_real_affine_perturbation (V U : H →L[ℂ] H)
    (hV : V.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric) (t : ℝ) :
    (V+(t : ℂ) • U).toLinearMap.IsSymmetric :=
  hV.add (hU.smul (Complex.conj_ofReal t))

/-- The ordered eigenvalues of the finite affine sections have exactly
the lower and upper slopes given by the physical form bounds. -/
theorem compressionEigenvalue_affine_slopes
    (d : ι → ℝ) (V U : H →L[ℂ] H)
    (hV : V.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric)
    {a c : ℝ}
    (ha : ∀ u, a*‖u‖^2 ≤ (inner ℂ u (U u)).re)
    (hc : ∀ u, (inner ℂ u (U u)).re ≤ c*‖u‖^2)
    {s t : ℝ} (hst : s ≤ t) (j : Fin (Module.finrank ℂ (EuclideanSpace ℂ S))) :
    a*(t-s) ≤ compressionEigenvalue b S d _ (symmetric_real_affine_perturbation V U hV hU t) j -
      compressionEigenvalue b S d _ (symmetric_real_affine_perturbation V U hV hU s) j ∧
    compressionEigenvalue b S d _ (symmetric_real_affine_perturbation V U hV hU t) j -
      compressionEigenvalue b S d _ (symmetric_real_affine_perturbation V U hV hU s) j ≤ c*(t-s) := by
  let X (r : ℝ) := diagonalPlusBoundedCompression b S d (V+(r : ℂ) • U)
  let hX (r : ℝ) := diagonalPlusBoundedCompression_symmetric b S d
    (V+(r : ℂ) • U) (symmetric_real_affine_perturbation V U hV hU r)
  have hdiff (z : EuclideanSpace ℂ S) :
      (inner ℂ z (X t z)).re - (inner ℂ z (X s z)).re =
        (t-s)*(inner ℂ (compressionSynthesis b S z) (U (compressionSynthesis b S z))).re := by
    dsimp only [X]
    rw [re_inner_diagonalPlusBoundedCompression,re_inner_diagonalPlusBoundedCompression]
    simp only [add_apply,smul_apply,inner_add_right,
      inner_smul_right,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  have h₀ (z : EuclideanSpace ℂ S) :
      (inner ℂ z (X s z)).re + (a*(t-s))*‖z‖^2 ≤ (inner ℂ z (X t z)).re := by
    have h := mul_le_mul_of_nonneg_left (ha (compressionSynthesis b S z)) (sub_nonneg.mpr hst)
    rw [compressionSynthesis_norm] at h
    nlinarith only [h,hdiff z]
  have h₁ (z : EuclideanSpace ℂ S) :
      (inner ℂ z (X t z)).re + (-(c*(t-s)))*‖z‖^2 ≤ (inner ℂ z (X s z)).re := by
    have h := mul_le_mul_of_nonneg_left (hc (compressionSynthesis b S z)) (sub_nonneg.mpr hst)
    rw [compressionSynthesis_norm] at h
    nlinarith only [h,hdiff z]
  change a*(t-s) ≤ (hX t).eigenvalues rfl j-(hX s).eigenvalues rfl j ∧
    (hX t).eigenvalues rfl j-(hX s).eigenvalues rfl j ≤ c*(t-s)
  constructor
  · linarith only [eigenvalue_add_le_of_re_inner_le (X s) (X t) (hX s) (hX t) rfl _ h₀ j]
  · linarith only [eigenvalue_add_le_of_re_inner_le (X t) (X s) (hX t) (hX s) rfl _ h₁ j]

end PeriodicAcoustic.Class37

