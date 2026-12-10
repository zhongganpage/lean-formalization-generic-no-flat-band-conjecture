import PeriodicAcoustic.ShearAdjustment

/-! Base-field and admissibility bookkeeping for the shear family. Every
bounded symmetric physical base is allowed. A shear preserves the existence
of a positive ellipticity floor, although its numerical value can change. -/

noncomputable section
open Set MeasureTheory UnitAddTorus
open scoped Matrix ContDiff BigOperators
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem transverse_derivative {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (i : Fin 3) :
    TransverseFunction (realCoordinateDeriv i ψ) := by
  intro x y h
  unfold realCoordinateDeriv
  congr 1
  funext t
  apply hp
  intro l hl
  simp [Pi.add_apply,h l hl]

private theorem shearMatrix_on_translate {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (ξ : Cell → ℝ) (x : Cell) :
    displacementMatrix (shearDisplacement ψ) (displacementMap (shearDisplacement ξ) x) =
      displacementMatrix (shearDisplacement ψ) x := by
  simp only [shearMatrix hp,transverse_shear_eq (transverse_derivative hp _) ξ]
  rfl

theorem shearPullbackField_inverse {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (A : Field) :
    shearPullbackField ψ (shearPullbackField (-ψ) A) = A := by
  have hn : TransverseFunction (-ψ) := fun y z h => congrArg Neg.neg (hp y z h)
  funext x
  let S := fieldMatrix (displacementMatrix (shearDisplacement ψ)) x
  let R := fieldMatrix (displacementMatrix (shearDisplacement (-ψ))) x
  have he : S*R=1 := by simpa only [neg_neg] using shearMatrix_inverse hn x
  simp only [shearPullbackField, fieldMatrix,neg_neg,shearMap_leftInverse hp x,
    shearMatrix_on_translate hn]
  change S*(R*fieldMatrix A x*Rᵀ)*Sᵀ=fieldMatrix A x
  calc
    _ = (S*R)*fieldMatrix A x*(S*R)ᵀ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = _ := by simp [he]

private theorem shearChart {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    BoundedChartMap (displacementMap (shearDisplacement (-ψ))) := by
  have hh : SmoothDisplacement (shearDisplacement (-ψ)) := smooth_shearDisplacement hψ.neg
  have hn : TransverseFunction (-ψ) := fun y z h => congrArg Neg.neg (hp y z h)
  apply BoundedChartMap.of_integral_substitution _ hh.map_continuous.measurable
    (fun _ => (1:ℝ)) (integrable_const 1) 1 zero_lt_one (Filter.Eventually.of_forall fun _ => le_rfl)
  intro g
  simpa only [shearJacobian hn] using hh.integral_substitution
    ⟨(shearLift_leftInverse hp).injective,(shearLift_rightInverse hp).surjective⟩ g

theorem shearPullbackField_bounded {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) {A : Field} (hA : BoundedField A) :
    BoundedField (shearPullbackField ψ A) := by
  let S := displacementMatrix (shearDisplacement ψ)
  let F := displacementMap (shearDisplacement (-ψ))
  have hf := (shearChart hp hψ).quasiMeasurePreserving
  have hS := continuous_boundedField (smooth_shearDisplacement hψ).matrix_continuous
  have he (x : Cell) (i j : Fin 3) :
      shearPullbackField ψ A x i j = ∑ l,∑ m,S x i l * A (F x) l m * S x j m :=
    shearPullbackField_entry ψ A x i j
  constructor
  · intro i j
    simp only [he]
    apply Finset.aestronglyMeasurable_fun_sum; intro l _
    apply Finset.aestronglyMeasurable_fun_sum; intro m _
    exact ((hS.measurable i l).mul ((hA.measurable l m).comp_quasiMeasurePreserving hf)).mul (hS.measurable j m)
  · obtain ⟨b,hb⟩ := hA.bound
    obtain ⟨d,hd⟩ := hS.bound
    have hb' : ∀ᵐ x ∂(volume : Measure Cell), ∀ i j, |A (F x) i j| ≤ |b| :=
      hf.ae (ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (hb i j).mono fun _ h => h.trans (le_abs_self _))
    have hd' : ∀ᵐ x ∂(volume : Measure Cell), ∀ i j, |S x i j| ≤ |d| :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => (hd i j).mono fun _ h => h.trans (le_abs_self _)
    refine ⟨(∑ _ : Fin 3,∑ _ : Fin 3, |d| * |b| * |d|), fun i j => ?_⟩
    filter_upwards [hb',hd'] with x hx hy
    rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum; intro l _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum; intro m _
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul (hy i l) (hx l m) (abs_nonneg _) (abs_nonneg _))
      (hy j m) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem shearPullbackField_symmetric (ψ : Cell → ℝ) {A : Field} (hs : ∀ x i j, A x i j = A x j i) :
    ∀ x i j, shearPullbackField ψ A x i j = shearPullbackField ψ A x j i := by
  intro x i j
  have hM (y : Cell) : (fieldMatrix A y)ᵀ=fieldMatrix A y := Matrix.ext fun l m => hs y m l
  let S := fieldMatrix (displacementMatrix (shearDisplacement ψ)) x
  let M := fieldMatrix A (displacementMap (shearDisplacement (-ψ)) x)
  have hT : (fieldMatrix (shearPullbackField ψ A) x)ᵀ = fieldMatrix (shearPullbackField ψ A) x := by
    change (S*M*Sᵀ)ᵀ = S*M*Sᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, show Mᵀ = M from hM _, Matrix.mul_assoc]
  exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j i) hT

private theorem quadratic_as_dot (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Phase) :
    ∑ i,∑ j,M i j*(v i*v j)=v ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem shearPullbackField_elliptic {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) {A : Field} {a : ℝ} (ha : 0<a) (hA : RealElliptic A a) :
    ∃ b>0, RealElliptic (shearPullbackField ψ A) b := by
  let S := displacementMatrix (shearDisplacement ψ)
  let R := displacementMatrix (shearDisplacement (-ψ))
  let N (x : Cell) := 1+∑ i,∑ j,(R x j i)^2
  have hn : TransverseFunction (-ψ) := fun y z h => congrArg Neg.neg (hp y z h)
  have hR : SmoothDisplacement (shearDisplacement (-ψ)) := smooth_shearDisplacement hψ.neg
  have hN : Continuous N := continuous_const.add (continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => (hR.matrix_continuous _ _).pow 2)
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set Cell).Nonempty) hN.continuousOn
  have hzpos : 0 < N z := by dsimp [N]; positivity
  refine ⟨a/N z, div_pos ha hzpos, fun x v => ?_⟩
  let w : Phase := (fieldMatrix S x)ᵀ *ᵥ v
  have hSR : fieldMatrix S x * fieldMatrix R x = 1 := by simpa only [neg_neg] using shearMatrix_inverse hn x
  have hw : (fieldMatrix R x)ᵀ *ᵥ w = v := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,hSR,Matrix.transpose_one,Matrix.one_mulVec]
  have hv : ∑ i,v i^2 ≤ N z*(∑ i,w i^2) := by
    calc
      _ = ∑ i,((fieldMatrix R x)ᵀ *ᵥ w) i^2 := by rw [hw]
      _ ≤ (∑ i,∑ j, (R x j i)^2) * (∑ i,w i^2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ((fieldMatrix R x)ᵀ i) w
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (hz (mem_univ x))) (by positivity)
  let M := fieldMatrix A (displacementMap (shearDisplacement (-ψ)) x)
  change a/N z * _ ≤ ∑ i,∑ j,(fieldMatrix S x*M*(fieldMatrix S x)ᵀ) i j*(v i*v j)
  rw [quadratic_as_dot,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
  change _ ≤ w ⬝ᵥ (M *ᵥ w)
  rw [← quadratic_as_dot]
  calc
    _ ≤ (a/N z)*(N z*(∑ i,w i^2)) := mul_le_mul_of_nonneg_left hv (div_nonneg ha.le hzpos.le)
    _ = a*(∑ i,w i^2) := by field_simp
    _ ≤ _ := hA _ w

/-- The same physical shear may act on every entry of any constant PSD
increment whose Fourier spectra have compact comparison gaps. The bound
counts actual two-fibre collisions (and hence includes flat bands). -/
theorem physicalShearAdjustment_collisions_countable {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j,A x i j=A x j i) (K : Fin 3 → Fin 3 → ℝ) (hK : ∀ i j,K i j=K j i)
    (hPSD : RealElliptic (constantTensor K hK).field 0) (k₀ k₁ : Phase)
    (hgap : ∀ M > 0, ∃ δ > 0, ∀ E ∈ Icc 0 M,
      eitherSpectralGap (range (constantModeEnergy K k₀)) (range (constantModeEnergy K k₁)) E δ) :
    let P := shearPullbackField ψ (constantTensor K hK).field
    {s : ℝ | (∃ a>0, RealElliptic (affineField A P s) a) ∧
      ∃ E, Present (affineField A P s) k₀ E ∧ Present (affineField A P s) k₁ E}.Countable := by
  let P := (constantTensor K hK).field
  let C := shearPullbackField (-ψ) A
  have hn : TransverseFunction (-ψ) := fun y z h => congrArg Neg.neg (hp y z h)
  have hC : BoundedField C := shearPullbackField_bounded hn hψ.neg hA
  have h := constantAdjustment_collisions_countable C hC (shearPullbackField_symmetric _ hs) K hK hPSD k₀ k₁ hgap
  apply h.mono
  rintro s ⟨⟨a,ha,hfloor⟩,E,h₀,h₁⟩
  have he : shearPullbackField (-ψ) (affineField A (shearPullbackField ψ P) s) = affineField C P s := by
    rw [shearPullbackField_affine]
    congr 1
    simpa only [neg_neg] using shearPullbackField_inverse hn P
  have hpres (k : Phase) : Present (affineField A (shearPullbackField ψ P) s) k E ↔
      Present (affineField C P s) k E := by
    rw [← he]
    exact (shearPullbackField_present_iff hn hψ.neg _ k E).symm
  refine ⟨?_,E,(hpres _).mp h₀,(hpres _).mp h₁⟩
  obtain ⟨b,hb,hb'⟩ := shearPullbackField_elliptic hn hψ.neg ha hfloor
  exact ⟨b,hb,he ▸ hb'⟩

/-- Every bounded, pointwise symmetric physical tensor A is a permitted
base. The material parameter ranges over the full uniform ellipticity
domain of the physical family A+sXXᵀ, with no condition at s=0. -/
theorem physicalShearRankOne_flat_parameters_countable {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j=A x j i) (d : Index) (hd : ∃ j,d j≠0) :
    {s : ℝ | (∃ a>0, RealElliptic (affineField A (shearRankOne ψ (fun j => (d j:ℝ))) s) a) ∧
      ¬ NoFlatOn (affineField A (shearRankOne ψ (fun j => (d j:ℝ))) s) univ}.Countable := by
  let v : Phase := fun j => (d j:ℝ)
  let C := shearPullbackField (-ψ) A
  have hn : TransverseFunction (-ψ) := fun y z h => congrArg Neg.neg (hp y z h)
  have hC : BoundedField C := shearPullbackField_bounded hn hψ.neg hA
  have he : shearPullbackField ψ C = A := shearPullbackField_inverse hp A
  have hR : shearPullbackField (-ψ) (shearRankOne ψ v) = fun _ i j => v i*v j := by
    rw [← shearPullbackField_rankOne]
    simpa only [neg_neg] using shearPullbackField_inverse hn (fun _ i j => v i*v j)
  have h := shearRankOne_flat_parameters_countable hp hψ C hC (shearPullbackField_symmetric _ hs) d hd
  rw [he] at h
  apply h.mono
  rintro s ⟨⟨a,ha,hfloor⟩,hbad⟩
  refine ⟨?_,hbad⟩
  obtain ⟨b,hb,hb'⟩ := shearPullbackField_elliptic hn hψ.neg ha hfloor
  refine ⟨b,hb,?_⟩
  change RealElliptic (shearPullbackField (-ψ) (affineField A (shearRankOne ψ v) s)) b at hb'
  rw [shearPullbackField_affine,hR] at hb'
  intro x w
  simpa only [affineField,constantTensor_field] using hb' x w

end PeriodicAcoustic
