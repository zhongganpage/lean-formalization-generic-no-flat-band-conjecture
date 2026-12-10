import PeriodicAcoustic.Class214InverseTracePhysical
import PeriodicAcoustic.Class214DeterminantPhysical

/-! The two physical path forms are analytic on open elliptic scale
intervals containing every nonnegative scale. -/

noncomputable section

open Set
open scoped InnerProductSpace BigOperators

namespace PeriodicAcoustic.Class214

set_option backward.isDefEq.respectTransparency false

local instance pencilGraphNormedSpace (k : Phase) : NormedSpace ℂ (formGraph k) :=
  (Submodule.innerProductSpace (formGraph k)).toNormedSpace

theorem inverseTraceField_bounded (A : Field) (hA : BoundedField A)
    (a b : ℝ) (t y : Fin 3) (s : ℝ) : BoundedField (inverseTraceField A a b t y s) :=
  affineField_bounded _ _
    (affineField_bounded _ _ hA (axialStiffnessField_bounded t) _) (axialStiffnessField_bounded y) _

theorem determinantField_bounded (A : Field) (hA : BoundedField A)
    (P : Fin 3 → Fin 3 → ℝ) (hP : ∀ i j, P i j = P j i) (q : ℕ) (γ : ℝ)
    (t : Fin 3) (s : ℝ) : BoundedField (determinantField A P hP q γ t s) :=
  affineField_bounded _ _
    (affineField_bounded _ _ hA (axialStiffnessField_bounded t) _) (constantTensor P hP).boundedField _

private theorem affineBackgroundOperator (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (s : ℝ) :
    axialBackgroundOperator (affineField A B s) (affineField_bounded A B hA hB s) W k =
      axialBackgroundOperator A hA W k + (s : ℂ) • axialBackgroundOperator B hB 0 k := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  simp only [add_apply,smul_apply,inner_add_right,inner_smul_right,
    inner_axialBackgroundOperator,affineField_weakForm A B hA hB,
    zero_apply,inner_zero_right,add_zero]
  ring

set_option maxHeartbeats 1200000 in
theorem inverseTraceField_pencil_analyticAt (A : Field) (hA : BoundedField A)
    (W : CellL2 →L[ℂ] CellL2) (a b : ℝ) (t y : Fin 3) (k : Phase) {s : ℝ}
    (hs : a^2+(a+b)*s ≠ 0) :
    AnalyticAt ℝ (fun z => axialBackgroundOperator (inverseTraceField A a b t y z)
      (inverseTraceField_bounded A hA a b t y z) W k) s := by
  let K := axialStiffnessField t
  let Q := axialStiffnessField y
  have hf : (fun z => axialBackgroundOperator (inverseTraceField A a b t y z)
      (inverseTraceField_bounded A hA a b t y z) W k) =
      (fun z : ℝ => axialBackgroundOperator A hA W k +
        (z : ℂ) • axialBackgroundOperator K (axialStiffnessField_bounded t) 0 k +
        ((-inverseTraceSubtraction a b z : ℝ) : ℂ) •
          axialBackgroundOperator Q (axialStiffnessField_bounded y) 0 k) := by
    funext z
    change axialBackgroundOperator (affineField (affineField A K z) Q (-inverseTraceSubtraction a b z))
      (inverseTraceField_bounded A hA a b t y z) W k = _
    rw [affineBackgroundOperator _ Q (affineField_bounded A K hA (axialStiffnessField_bounded t) z)
      (axialStiffnessField_bounded y),affineBackgroundOperator A K hA (axialStiffnessField_bounded t)]
  rw [hf]
  have hδ := (inverseTraceSubtraction_analyticAt hs).neg
  have hz : AnalyticAt ℝ (fun z : ℝ => ((-inverseTraceSubtraction a b z : ℝ) : ℂ)) s :=
    (Complex.ofRealCLM.analyticAt _).comp hδ
  exact (analyticAt_const.add ((Complex.ofRealCLM.analyticAt s).smul analyticAt_const)).add
    (hz.smul analyticAt_const)

set_option maxHeartbeats 1200000 in
theorem determinantField_pencil_analyticAt (A : Field) (hA : BoundedField A)
    (W : CellL2 →L[ℂ] CellL2) (P : Fin 3 → Fin 3 → ℝ) (hP : ∀ i j, P i j = P j i)
    (q : ℕ) (γ : ℝ) (t : Fin 3) (k : Phase) {s : ℝ} (hs : 0 < 1+γ*s) :
    AnalyticAt ℝ (fun z => axialBackgroundOperator (determinantField A P hP q γ t z)
      (determinantField_bounded A hA P hP q γ t z) W k) s := by
  let K := axialStiffnessField t
  let Q := (constantTensor P hP).field
  have hf : (fun z => axialBackgroundOperator (determinantField A P hP q γ t z)
      (determinantField_bounded A hA P hP q γ t z) W k) =
      (fun z : ℝ => axialBackgroundOperator A hA W k +
        (z : ℂ) • axialBackgroundOperator K (axialStiffnessField_bounded t) 0 k +
        (passiveScale q γ z : ℂ) • axialBackgroundOperator Q (constantTensor P hP).boundedField 0 k) := by
    funext z
    change axialBackgroundOperator (affineField (affineField A K z) Q (passiveScale q γ z))
      (determinantField_bounded A hA P hP q γ t z) W k = _
    rw [affineBackgroundOperator _ Q (affineField_bounded A K hA (axialStiffnessField_bounded t) z)
      (constantTensor P hP).boundedField,affineBackgroundOperator A K hA (axialStiffnessField_bounded t)]
  rw [hf]
  have hz : AnalyticAt ℝ (fun z : ℝ => (passiveScale q γ z : ℂ)) s :=
    (Complex.ofRealCLM.analyticAt _).comp (passiveScale_analyticAt q hs)
  exact (analyticAt_const.add ((Complex.ofRealCLM.analyticAt s).smul analyticAt_const)).add
    (hz.smul analyticAt_const)

private theorem quadratic_affine (A B : Field) (s : ℝ) (x : Cell) (v : Fin 3 → ℝ) :
    (∑ i, ∑ j, affineField A B s x i j * (v i*v j)) =
      (∑ i, ∑ j, A x i j * (v i*v j)) + s*(∑ i, ∑ j, B x i j * (v i*v j)) := by
  simp only [affineField,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

private theorem inverseTraceSubtraction_lt_limit {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 0 < a^2+(a+b)*s) : inverseTraceSubtraction a b s < b^2/(a+b) := by
  unfold inverseTraceSubtraction
  apply (div_lt_div_iff₀ h (add_pos ha hb)).mpr
  nlinarith only [mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)]

/-- The inverse-trace path is uniformly elliptic on the entire
nonnegative ray, with a nonempty extension through zero. -/
theorem inverseTraceField_elliptic_of_reserve (A : Field)
    {a b ell s : ℝ} (ha : 0 < a) (hb : 0 < b) (hell : 0 < ell)
    (t y : Fin 3) (hA : RealElliptic (inverseTraceFloorField A a b y) ell)
    (hs : -(ell/2) ≤ s) (hden : 0 < a^2+(a+b)*s) :
    RealElliptic (inverseTraceField A a b t y s) (ell/2) := by
  intro x v
  have hf := hA x v
  unfold inverseTraceFloorField at hf
  rw [quadratic_affine,axialStiffnessField_real_pairing] at hf
  unfold inverseTraceField
  rw [quadratic_affine,quadratic_affine,axialStiffnessField_real_pairing,
    axialStiffnessField_real_pairing]
  have hsum : 0 ≤ ∑ i, v i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hv : v t^2 ≤ ∑ i, v i^2 := Finset.single_le_sum
    (fun i _ => sq_nonneg (v i)) (Finset.mem_univ t)
  have hl := mul_le_mul_of_nonneg_right hs (sq_nonneg (v t))
  have hm := mul_le_mul_of_nonneg_left hv (half_pos hell).le
  have hd := mul_nonneg (sub_nonneg.mpr (inverseTraceSubtraction_lt_limit ha hb hden).le)
    (sq_nonneg (v y))
  nlinarith only [hf,hsum,hl,hm,hd]

/-- Active and passive floors combine without imposing a common
large-scale floor on the decaying passive block. -/
theorem determinantField_elliptic_of_block_floors (A : Field)
    (P : Fin 3 → Fin 3 → ℝ) (hP : ∀ i j, P i j = P j i) (I : Finset (Fin 3))
    (q : ℕ) (γ : ℝ) (t : Fin 3) (ht : t ∈ I) {a b s : ℝ}
    (ha : 0 < a) (hs : -(a/2) ≤ s) (hp : 0 < 1+γ*s)
    (hA : ∀ x (v : Fin 3 → ℝ), a*(∑ i ∈ I, v i^2) ≤ ∑ i, ∑ j, A x i j * (v i*v j))
    (hB : ∀ (v : Fin 3 → ℝ), b*(∑ i ∈ Finset.univ \ I, v i^2) ≤ ∑ i, ∑ j, P i j * (v i*v j)) :
    RealElliptic (determinantField A P hP q γ t s) (min (a/2) (passiveScale q γ s*b)) := by
  intro x v
  let ra := ∑ i ∈ I, v i^2
  let rp := ∑ i ∈ Finset.univ \ I, v i^2
  let m := min (a/2) (passiveScale q γ s*b)
  have hsum : rp+ra = ∑ i, v i^2 := by
    exact Finset.sum_sdiff (Finset.subset_univ I)
  have hra : 0 ≤ ra := Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  have hrp : 0 ≤ rp := Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  have hv : v t^2 ≤ ra := Finset.single_le_sum (fun i _ => sq_nonneg (v i)) ht
  have hh := hA x v
  have hs₁ := mul_le_mul_of_nonneg_right hs (sq_nonneg (v t))
  have hs₂ := mul_le_mul_of_nonneg_left hv (half_pos ha).le
  have hb := mul_le_mul_of_nonneg_left (hB v) (passiveScale_positive q hp).le
  have hma := mul_le_mul_of_nonneg_right (min_le_left (a/2) (passiveScale q γ s*b)) hra
  have hmp := mul_le_mul_of_nonneg_right (min_le_right (a/2) (passiveScale q γ s*b)) hrp
  change m*(∑ i, v i^2) ≤ ∑ i, ∑ j, determinantField A P hP q γ t s x i j * (v i*v j)
  unfold determinantField
  rw [quadratic_affine,quadratic_affine,axialStiffnessField_real_pairing,← hsum]
  simp only [constantTensor_field]
  dsimp only [m]
  nlinarith only [hh,hs₁,hs₂,hb,hma,hmp]

end PeriodicAcoustic.Class214
