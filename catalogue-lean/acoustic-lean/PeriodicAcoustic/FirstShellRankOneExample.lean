import PeriodicAcoustic.FirstShellGram
import PeriodicAcoustic.FirstShellExplicitWindow
import PeriodicAcoustic.RationalComplexFourier
import PeriodicAcoustic.IntegralDirection
import PeriodicAcoustic.DirectionNoFlat

/-! The cyclic rank-one tensor from the first-shell improvement. The
three-term Fourier expansion of each entry of the generating vector
gives finite, exact Gaussian-rational material coefficients. -/

noncomputable section

open Set MeasureTheory UnitAddTorus Matrix
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private def nextAxis (i : Fin 3) : Fin 3 := i + 1

private def axisFrequency (i : Fin 3) : Index := Pi.single i 1

/-- The cyclic vector with components `1+sin(2π x₍ᵢ₊₁₎)`. The sine
is the imaginary part of the unit-torus character. -/
def firstShellRankOneVector (x : Cell) (i : Fin 3) : ℝ :=
  1 + (mFourier (axisFrequency (nextAxis i)) x).im

theorem firstShellRankOneVector_realCoordinates (x : Phase) (i : Fin 3) :
    firstShellRankOneVector (fun j => (x j : UnitAddCircle)) i =
      1 + Real.sin (2*Real.pi*x (i+1)) := by
  unfold firstShellRankOneVector axisFrequency nextAxis
  rw [mFourier_single,fourier_coe_apply]
  have he : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x (i+1) : ℂ) /
      ((1 : ℝ) : ℂ) = ((2*Real.pi*x (i+1) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he]
  simp [Complex.exp_im,Complex.mul_im,Complex.mul_re]

private def vFrequency (i h : Fin 3) : Index :=
  ![0, axisFrequency (nextAxis i), -axisFrequency (nextAxis i)] h

private def vAmplitude (h : Fin 3) : GaussianRat :=
  ![1, ⟨0, -1/2⟩, ⟨0, 1/2⟩] h

private theorem vFourier (i : Fin 3) (x : Cell) :
    (firstShellRankOneVector x i : ℂ) =
      ∑ h : Fin 3, GaussianRat.toComplex (vAmplitude h) * mFourier (vFrequency i h) x := by
  simp only [Fin.sum_univ_three,vFrequency,vAmplitude,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two, mFourier_zero, ContinuousMap.one_apply]
  change (firstShellRankOneVector x i : ℂ) = GaussianRat.toComplex 1 * 1 +
    GaussianRat.toComplex ⟨0,-1/2⟩ * mFourier (axisFrequency (nextAxis i)) x +
    GaussianRat.toComplex ⟨0,1/2⟩ * mFourier (-axisFrequency (nextAxis i)) x
  rw [mFourier_neg, map_one]
  apply Complex.ext
  all_goals
    norm_num [firstShellRankOneVector,GaussianRat.toComplex_eq,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  all_goals ring

private def productFrequencies : Finset Index :=
  (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3 × Fin 3)).image
    fun t => vFrequency t.1 t.2.2.1 + vFrequency t.2.1 t.2.2.2

private theorem pairFrequency_mem (i j h k : Fin 3) :
    vFrequency i h + vFrequency j k ∈ productFrequencies :=
  Finset.mem_image.mpr ⟨(i,j,h,k),Finset.mem_univ _,rfl⟩

private theorem zero_mem_productFrequencies : (0 : Index) ∈ productFrequencies := by
  simpa only [show vFrequency 0 0 = 0 from rfl, add_zero] using pairFrequency_mem 0 0 0 0

private def productCoefficient (g : Index) (i j : Fin 3) : GaussianRat :=
  ∑ h : Fin 3, ∑ k : Fin 3,
    if vFrequency i h + vFrequency j k = g then vAmplitude h * vAmplitude k else 0

private theorem productCoefficient_symm (g : Index) (i j : Fin 3) :
    productCoefficient g i j = productCoefficient g j i := by
  unfold productCoefficient
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro k _
  rw [add_comm (vFrequency i k),mul_comm (vAmplitude k)]

/-- Fourier data for the unscaled excess field `vvᵀ`. Both signs of
each nonzero frequency are stored. Each carries half the coefficient
because the tensor representation also adds its conjugate. -/
def firstShellRankOneDefectData : RationalTrigTensor where
  frequencies := productFrequencies.erase 0
  background i j := (productCoefficient 0 i j).re
  amplitude g i j := QuadraticAlgebra.C (1/2) * productCoefficient g i j
  background_symm i j := congrArg QuadraticAlgebra.re (productCoefficient_symm 0 i j)
  amplitude_symm g _ i j := by rw [productCoefficient_symm g i j]

private theorem productFourier (i j : Fin 3) (x : Cell) :
    ∑ g ∈ productFrequencies, GaussianRat.toComplex (productCoefficient g i j) * mFourier g x =
      (firstShellRankOneVector x i : ℂ) * (firstShellRankOneVector x j : ℂ) := by
  rw [vFourier,vFourier,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let F (g : Index) (h k : Fin 3) :=
    if vFrequency i h + vFrequency j k = g then
      (GaussianRat.toComplex (vAmplitude h) * GaussianRat.toComplex (vAmplitude k)) * mFourier g x
    else 0
  have hF (g : Index) :
      GaussianRat.toComplex (productCoefficient g i j) * mFourier g x = ∑ h : Fin 3, ∑ k : Fin 3, F g h k := by
    unfold productCoefficient
    simp only [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro k _
    by_cases he : vFrequency i h + vFrequency j k = g <;> simp [F,he]
  simp_rw [hF]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single_of_mem (vFrequency i h + vFrequency j k) (pairFrequency_mem i j h k)]
  · simp only [F,ite_true,mFourier_add]
    ring
  · intro g _ hg
    simp [F,Ne.symm hg]

theorem firstShellRankOneDefectData_field (x : Cell) (i j : Fin 3) :
    firstShellRankOneDefectData.toTrig.field x i j =
      firstShellRankOneVector x i * firstShellRankOneVector x j := by
  have h := congrArg Complex.re (productFourier i j x)
  rw [← Finset.insert_erase zero_mem_productFrequencies,
    Finset.sum_insert (Finset.notMem_erase _ _)] at h
  have hreal : ((firstShellRankOneVector x i : ℂ) * (firstShellRankOneVector x j : ℂ)).re =
      firstShellRankOneVector x i * firstShellRankOneVector x j := by simp [Complex.mul_re]
  simp only [Complex.add_re,Complex.re_sum,mFourier_zero,ContinuousMap.one_apply,mul_one,hreal] at h
  rw [← h]
  change ((productCoefficient 0 i j).re : ℝ) +
    (∑ g ∈ productFrequencies.erase 0,
      2 * (GaussianRat.toComplex (QuadraticAlgebra.C (1/2) * productCoefficient g i j) *
        mFourier g x).re) = _
  rw [show ((productCoefficient 0 i j).re : ℝ) =
    (GaussianRat.toComplex (productCoefficient 0 i j)).re by rw [GaussianRat.toComplex_eq]]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [show GaussianRat.toComplex (QuadraticAlgebra.C (1/2) * productCoefficient g i j) =
    (1/2 : ℂ) * GaussianRat.toComplex (productCoefficient g i j) by simp [map_mul]]
  rw [mul_assoc]
  norm_num [Complex.mul_re]
  ring

/-- The scalar background `aI` plus a rank-one excess of strength `s`.
The source example takes `s=1`. -/
def firstShellRankOneTensor (a s : ℝ) : TrigTensor where
  frequencies := firstShellRankOneDefectData.frequencies
  background i j := (if i = j then a else 0) + s * (firstShellRankOneDefectData.background i j : ℝ)
  amplitude g i j := (s : ℂ) * GaussianRat.toComplex (firstShellRankOneDefectData.amplitude g i j)
  background_symm i j := by
    rw [firstShellRankOneDefectData.background_symm i j]
    by_cases h : i=j
    · subst j
      rfl
    · simp [h,Ne.symm h]
  amplitude_symm g hg i j := by rw [firstShellRankOneDefectData.amplitude_symm g hg i j]

theorem firstShellRankOneTensor_field (a s : ℝ) (x : Cell) (i j : Fin 3) :
    (firstShellRankOneTensor a s).field x i j =
      (if i = j then a else 0) + s * (firstShellRankOneVector x i * firstShellRankOneVector x j) := by
  rw [← firstShellRankOneDefectData_field x i j]
  simp only [TrigTensor.field,firstShellRankOneTensor,RationalTrigTensor.toTrig,mul_add]
  simp_rw [mul_assoc,Complex.re_ofReal_mul,mul_left_comm (2 : ℝ),Finset.mul_sum]
  rw [add_assoc]

private theorem firstShellRankOneVector_bounds (x : Cell) (i : Fin 3) :
    0 ≤ firstShellRankOneVector x i ∧ firstShellRankOneVector x i ≤ 2 := by
  have h := ((mFourier (axisFrequency (nextAxis i))).norm_coe_le_norm x).trans_eq
    (mFourier_norm (n := axisFrequency (nextAxis i)))
  have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans h)
  unfold firstShellRankOneVector
  exact ⟨by linarith only [hi.1],by linarith only [hi.2]⟩

theorem firstShellRankOneTensor_quadratic (a s : ℝ) (x : Cell) (z : Phase) :
    (∑ i, ∑ j, (firstShellRankOneTensor a s).field x i j * (z i * z j)) =
      a*(∑ i, z i ^ 2) + s*(∑ i, firstShellRankOneVector x i * z i)^2 := by
  simp only [firstShellRankOneTensor_field,Fin.sum_univ_three]
  norm_num [show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]
  ring

theorem firstShellRankOneTensor_realElliptic (a : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    RealElliptic (firstShellRankOneTensor a s).field a := by
  intro x z
  rw [firstShellRankOneTensor_quadratic]
  exact le_add_of_nonneg_right (mul_nonneg hs (sq_nonneg _))

theorem firstShellRankOneTensor_upper (a : ℝ) {s : ℝ} (hs : 0 ≤ s) (x : Cell) (z : Phase) :
    (∑ i, ∑ j, (firstShellRankOneTensor a s).field x i j * (z i * z j)) ≤ (a+12*s)*(∑ i, z i^2) := by
  rw [firstShellRankOneTensor_quadratic,add_mul]
  apply add_le_add_right
  rw [mul_comm 12, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hs
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (firstShellRankOneVector x) z
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  calc
    _ ≤ ∑ _i : Fin 3, (2 : ℝ)^2 := Finset.sum_le_sum fun i _ =>
      (sq_le_sq₀ (firstShellRankOneVector_bounds x i).1 (by norm_num)).mpr
        (firstShellRankOneVector_bounds x i).2
    _ = 12 := by norm_num

/-- The uniform upper comparison is attained at the quarter-period
point, with the generating vector parallel to the constant vector. -/
theorem firstShellRankOneTensor_upper_attained (a s : ℝ) :
    ∃ (x : Cell) (z : Phase), z ≠ 0 ∧
      (∑ i, ∑ j, (firstShellRankOneTensor a s).field x i j * (z i * z j)) =
        (a+12*s)*(∑ i, z i^2) := by
  let x : Cell := fun _ => ((1/4 : ℝ) : UnitAddCircle)
  let z : Phase := fun _ => 1
  have hv (i : Fin 3) : firstShellRankOneVector x i = 2 := by
    unfold firstShellRankOneVector axisFrequency
    rw [mFourier_single]
    change 1 + (fourier (T := 1) 1 ((1/4 : ℝ) : UnitAddCircle)).im = 2
    rw [fourier_coe_apply]
    have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1/4 : ℝ) : ℂ) /
        ((1 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h]
    norm_num [Complex.exp_im,Complex.mul_im,Complex.mul_re,Real.sin_pi_div_two]
  refine ⟨x,z,fun hz => by have h := congrFun hz (0 : Fin 3); norm_num [z] at h,?_⟩
  rw [firstShellRankOneTensor_quadratic]
  simp only [hv,z,Fin.sum_univ_three]
  ring

/-- The pointwise lower material bound is attained by a nonzero vector
orthogonal to the rank-one generating vector. -/
theorem firstShellRankOneTensor_floor_attained (a s : ℝ) (x : Cell) :
    ∃ z : Phase, z ≠ 0 ∧
      (∑ i, ∑ j, (firstShellRankOneTensor a s).field x i j * (z i * z j)) =
        a*(∑ i, z i^2) := by
  let v := firstShellRankOneVector x
  suffices ∃ z : Phase, z ≠ 0 ∧ ∑ i, v i * z i = 0 by
    obtain ⟨z,hz,hdot⟩ := this
    refine ⟨z,hz,?_⟩
    rw [firstShellRankOneTensor_quadratic,show ∑ i, firstShellRankOneVector x i*z i = 0 from hdot]
    ring
  by_cases h : v 0 = 0
  · let z : Phase := ![1,0,0]
    refine ⟨z,fun hz => by have h0 := congrFun hz (0 : Fin 3); norm_num [z] at h0,?_⟩
    simp [Fin.sum_univ_three,z,h]
  · let z : Phase := ![-v 1,v 0,0]
    refine ⟨z,fun hz => h (congrFun hz (1 : Fin 3)),?_⟩
    simp [Fin.sum_univ_three,z]
    ring

private theorem rankOneNormalizedEntry (m n : Index) :
    GaussianRat.toComplex (firstShellRankOneDefectData.pencilEntry 0 0 m n) =
      firstShellRankOneDefectData.toTrig.normalizedEntry 0 m n := by
  simp only [RationalTrigTensor.pencilEntry,Pi.zero_apply,add_zero,map_sub,map_sum,map_mul,
    RationalTrigTensor.coefficient_toComplex,GaussianRat.toComplex_real,TrigTensor.normalizedEntry,
    normalizedMomentum]
  split_ifs <;> push_cast <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem rankOneGramCheck :
    ∀ m n : firstPeriodicShellModes, firstShellRankOneDefectData.pencilEntry 0 0 m.1 n.1 =
      if m = n then QuadraticAlgebra.C (3/2) else 0 := by
  decide +kernel

/-- The unscaled excess has exact six-mode Gram matrix `6π² I`. -/
theorem firstShellRankOneDefectData_gram :
    firstShellGram firstShellRankOneDefectData.toTrig.field =
      ((6*Real.pi^2 : ℝ) : ℂ) • (1 : Matrix firstPeriodicShellModes firstPeriodicShellModes ℂ) := by
  ext m n
  rw [TrigTensor.firstShellGram_eq_normalizedEntry,← rankOneNormalizedEntry,rankOneGramCheck]
  by_cases h : m=n
  · simp [h]
    ring
  · simp [h]

private theorem firstShellRankOneDefect_weakForm_scale (s : ℝ) {k : Phase} (u v : FormVector k) :
    weakForm (firstShellRankOneTensor 0 s).field u v =
      (s : ℂ) * weakForm firstShellRankOneDefectData.toTrig.field u v := by
  unfold weakForm
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [pairing,firstShellRankOneTensor_field,ite_self,zero_add,← firstShellRankOneDefectData_field,
    Complex.ofReal_mul]
  simp_rw [mul_assoc,Finset.mul_sum]

/-- The exact Gram matrix of the strength-`s` excess field. -/
theorem firstShellRankOneTensor_gram (s : ℝ) :
    firstShellGram (firstShellRankOneTensor 0 s).field =
      ((6*s*Real.pi^2 : ℝ) : ℂ) • (1 : Matrix firstPeriodicShellModes firstPeriodicShellModes ℂ) := by
  ext m n
  change weakForm (firstShellRankOneTensor 0 s).field (modeVector 0 m.1) (modeVector 0 n.1) = _
  rw [firstShellRankOneDefect_weakForm_scale]
  change (s : ℂ) * firstShellGram firstShellRankOneDefectData.toTrig.field m n = _
  rw [firstShellRankOneDefectData_gram]
  simp only [Matrix.smul_apply,smul_eq_mul]
  push_cast
  ring

/-- In the source normalization `s=1`, the Gram floor is `6π²`. In the
scaled example `s=a`, it is `6aπ²`. -/
theorem firstShellRankOneTensor_gramFloor (s : ℝ) :
    firstShellGramFloor (firstShellRankOneTensor 0 s).field = 6*s*Real.pi^2 := by
  let D := (firstShellRankOneTensor 0 s).field
  let δ : ℝ := 6*s*Real.pi^2
  obtain ⟨⟨z,hz,hzg⟩,_⟩ := firstShellGramFloor_isLeast D
  have hnorm : ‖z‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
  have hrow (m : firstPeriodicShellModes) :
      ∑ n, firstShellGram D m n * z n = (δ : ℂ) * z m := by
    rw [show firstShellGram D = (δ : ℂ) • (1 : Matrix firstPeriodicShellModes firstPeriodicShellModes ℂ)
      from firstShellRankOneTensor_gram s,Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
    · simp
    · intro n _ hn
      simp [Ne.symm hn]
  have hterm (w : ℂ) : (conj w * ((δ : ℂ) * w)).re = δ * ‖w‖^2 := by
    rw [show conj w * ((δ : ℂ) * w) = (δ : ℂ) * (conj w * w) by ring,
      Complex.re_ofReal_mul,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,← Complex.sq_norm]
  rw [← hzg,firstShellGramEnergy]
  simp only [hrow,Complex.re_sum,hterm,← Finset.mul_sum,← PiLp.norm_sq_eq_of_L2,hnorm,one_pow,mul_one]
  rfl

private theorem pureAxisCoefficientCheck :
    ∀ j : Fin 3, firstShellRankOneDefectData.coefficient (axisFrequency (nextAxis j)) j j =
      ⟨0,-1⟩ := by
  decide +kernel

private theorem rankOneTensor_coefficient_nonzero_index (a s : ℝ) (g : Index) (i j : Fin 3)
    (hg : g ≠ 0) :
    (firstShellRankOneTensor a s).coefficient g i j =
      (s : ℂ) * firstShellRankOneDefectData.toTrig.coefficient g i j := by
  simp only [TrigTensor.coefficient,hg,ite_false,zero_add,firstShellRankOneTensor,
    RationalTrigTensor.toTrig,map_mul,Complex.conj_ofReal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h₁ : q=g <;> by_cases h₂ : -q=g <;> simp [h₁,h₂,mul_add]

theorem firstShellRankOneTensor_axis_coefficient (a s : ℝ) (j : Fin 3) :
    (firstShellRankOneTensor a s).coefficient (axisFrequency (nextAxis j)) j j = -(s : ℂ)*Complex.I := by
  have hg : axisFrequency (nextAxis j) ≠ 0 := by
    intro h
    have hn := congrFun h (nextAxis j)
    norm_num [axisFrequency] at hn
  rw [rankOneTensor_coefficient_nonzero_index a s _ j j hg,← RationalTrigTensor.coefficient_toComplex,
    pureAxisCoefficientCheck, show GaussianRat.toComplex (⟨0,-1⟩ : GaussianRat) = -Complex.I by
      apply Complex.ext <;> norm_num [GaussianRat.toComplex_eq]]
  ring

/-- All three coordinate directions occur in the effective Fourier
support of the rank-one example when the excess strength is nonzero. -/
theorem firstShellRankOneTensor_frequency_rank (a : ℝ) {s : ℝ} (hs : s ≠ 0) :
    Module.finrank ℝ (realFrequencySpan (firstShellRankOneTensor a s).effectiveFrequencies) = 3 := by
  let S := (firstShellRankOneTensor a s).effectiveFrequencies
  have hle : Module.finrank ℝ (realFrequencySpan S) ≤ 3 := by
    simpa [Phase,Module.finrank_fintype_fun_eq_card] using (realFrequencySpan S).finrank_le
  change Module.finrank ℝ (realFrequencySpan S) = 3
  by_contra hne
  obtain ⟨d,hd,ho⟩ := exists_integer_normal_of_finrank_le_two S (by omega)
  apply hd
  funext i
  let j := i - 1
  have hj : nextAxis j = i := by simp [nextAxis,j]
  have hf : axisFrequency (nextAxis j) ∈ S := by
    apply ((firstShellRankOneTensor a s).mem_effectiveFrequencies _).mpr
    refine ⟨j,j,?_⟩
    rw [firstShellRankOneTensor_axis_coefficient]
    exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hs)) Complex.I_ne_zero
  have h := ho (axisFrequency (nextAxis j)) hf
  rw [hj] at h
  change ∑ k, d k * axisFrequency i k = 0 at h
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h
  · simpa [axisFrequency] using h
  · intro k _ hk
    simp [axisFrequency,hk]

/-- The cyclic rank-one example has the explicit first-shell exclusion
with material bound `12s` and Gram floor `6sπ²`. -/
theorem firstShellRankOneTensor_noFlatOn_explicit {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    NoFlatOn (firstShellRankOneTensor a s).field
      (Ico 0 (4*Real.pi^2*a + firstShellGainRoot a (12*s) (6*s*Real.pi^2))) := by
  let D := (firstShellRankOneTensor 0 s).field
  have hfield : affineField D identityField a = (firstShellRankOneTensor a s).field := by
    funext x i j
    simp only [affineField,D,firstShellRankOneTensor_field,ite_self,zero_add,identityField]
    by_cases h : i=j <;> simp [h,add_comm]
  have hu (x : Cell) (z : Phase) :
      (∑ i, ∑ j, D x i j * (z i*z j)) ≤ (12*s)*∑ i, z i^2 := by
    simpa only [zero_add] using firstShellRankOneTensor_upper 0 hs x z
  have h := noFlatOn_firstShell_explicit D (firstShellRankOneTensor 0 s).boundedField
    (firstShellRankOneTensor 0 s).field_symmetric
    (firstShellRankOneTensor_realElliptic 0 hs) ha (by positivity) hu
  rw [hfield,show firstShellGramFloor D = 6*s*Real.pi^2 from firstShellRankOneTensor_gramFloor s] at h
  exact h

theorem firstShellRankOneTensor_explicit_endpoint_strict {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    4*Real.pi^2*a < 4*Real.pi^2*a + firstShellGainRoot a (12*s) (6*s*Real.pi^2) :=
  lt_add_of_pos_right _ (firstShellGainRoot_pos_lt ha (by positivity) (by positivity)).1

end PeriodicAcoustic
