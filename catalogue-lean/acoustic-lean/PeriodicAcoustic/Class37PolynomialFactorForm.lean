import PeriodicAcoustic.Class37SmoothSameSignWeighted

/-! The weak anticommutator identity for a smooth complex factor. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class43
attribute [local instance] circleHaarMeasureSpace

/-- A smooth factor with squared modulus alpha realizes the actual
physical multiplier pairing between arbitrary L² vectors. -/
theorem inner_smoothL2Mul_factor
    (α : Cell → ℝ) (hα : Continuous α) (F : Cell → ℂ) (hF : SmoothPeriodicScalar F)
    (hfactor : ∀ x, α x = Complex.normSq (F x)) (v u : CellL2) :
    inner ℂ (smoothL2Mul F hF v) (smoothL2Mul F hF u) =
      inner ℂ v (axialProfileMultiplier α hα u) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [continuousScalarL2Mul_ae ⟨F,hF.continuous⟩ v,
    continuousScalarL2Mul_ae ⟨F,hF.continuous⟩ u,
    fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 u] with x hv hu hαu
  change (smoothL2Mul F hF v) x = F x*v x at hv
  change (smoothL2Mul F hF u) x = F x*u x at hu
  change (axialProfileMultiplier α hα u) x = (α x : ℂ)*u x at hαu
  rw [hv,hu,hαu,hfactor x,Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.inner_apply,map_mul]
  ring

/-- The factor identity holds on the full shifted-gradient graph. The
second term is the logarithmic phase contribution before division by
the squared modulus, so the identity needs no nonvanishing assumption. -/
theorem axialAnticommutatorValue_smooth_factor
    (α : Cell → ℝ) (hα : Continuous α) (F : Cell → ℂ) (hF : SmoothPeriodicScalar F)
    (hfactor : ∀ x, α x = Complex.normSq (F x))
    (L : formGraph 0 →L[ℂ] formGraph 0)
    (hL : GraphMultiplier 0 (smoothL2Mul F hF)
      (fun j => smoothL2Mul (scalarMomentum j F) (smooth_scalarMomentum hF j)) L)
    (u : formGraph 0) :
    axialAnticommutatorValue (axialProfileMultiplier α hα) u =
      2*(inner ℂ (formGraphValue 0 (L u)) (formGraphGrad 0 0 (L u))).re -
        2*(inner ℂ (formGraphValue 0 (L u))
          (smoothL2Mul (scalarMomentum 0 F) (smooth_scalarMomentum hF 0) (formGraphValue 0 u))).re := by
  let U := formGraphValue 0 u
  let D := formGraphGrad 0 0 u
  let M := smoothL2Mul F hF
  let K := smoothL2Mul (scalarMomentum 0 F) (smooth_scalarMomentum hF 0)
  have hV : formGraphValue 0 (L u) = M U := hL.value u
  have hD : formGraphGrad 0 0 (L u) = M D+K U := hL.grad u 0
  have hp := inner_smoothL2Mul_factor α hα F hF hfactor
  have hs : (inner ℂ (M D) (M U)).re = (inner ℂ (M U) (M D)).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  change (inner ℂ D (axialProfileMultiplier α hα U)).re +
    (inner ℂ U (axialProfileMultiplier α hα D)).re =
      2*(inner ℂ (formGraphValue 0 (L u)) (formGraphGrad 0 0 (L u))).re -
        2*(inner ℂ (formGraphValue 0 (L u)) (K U)).re
  rw [hV,hD,inner_add_right,Complex.add_re,← hp D U,← hp U D,hs]
  ring

/-- A weak vector on the positive exterior has axial momentum at
least the first positive exterior Fourier momentum. -/
theorem formGraph_axialMomentum_re_lower_positive {N : ℕ} {u : formGraph 0}
    (hu : AxialL2SupportedOn (Ioi (N : ℤ)) (formGraphValue 0 u)) :
    (2*Real.pi*((N : ℝ)+1))*‖formGraphValue 0 u‖^2 ≤
      (inner ℂ (formGraphValue 0 u) (formGraphGrad 0 0 u)).re := by
  let f := formGraphValue 0 u
  let D := formGraphGrad 0 0 u
  let c := 2*Real.pi*((N : ℝ)+1)
  have hParseval : HasSum (fun n : Index => conj (mFourierCoeff f n)*mFourierCoeff D n)
      (inner ℂ f D) := by
    simpa only [L2.inner_def,RCLike.inner_apply'] using hasSum_prod_mFourierCoeff f D
  have hReal : HasSum (fun n : Index => axialLabelMomentum (n 0)*‖mFourierCoeff f n‖^2)
      (inner ℂ f D).re := by
    have hRe := Complex.reCLM.hasSum hParseval
    apply hRe.congr_fun
    intro n
    have hD : mFourierCoeff D n = (axialLabelMomentum (n 0) : ℂ)*mFourierCoeff f n := by
      have h : mFourierCoeff (formGraphGrad 0 0 u) n =
          (momentum 0 n 0 : ℂ)*mFourierCoeff (formGraphValue 0 u) n :=
        (mem_formGraph 0 u.1).mp u.2 0 n
      simpa only [D,f,axialLabelMomentum,momentum,Pi.zero_apply,add_zero] using h
    symm
    change (conj (mFourierCoeff f n)*mFourierCoeff D n).re = _
    rw [hD,mul_left_comm,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hpoint (n : Index) : c*‖mFourierCoeff f n‖^2 ≤ axialLabelMomentum (n 0)*‖mFourierCoeff f n‖^2 := by
    by_cases h : (N : ℤ) < n 0
    · have hN : (N : ℤ)+1 ≤ n 0 := by omega
      have hN' : (N : ℝ)+1 ≤ (n 0 : ℝ) := by exact_mod_cast hN
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN' (by positivity)) (sq_nonneg _)
    · have hz : mFourierCoeff f n = 0 := hu n h
      simp only [hz,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,le_rfl]
  change c*‖f‖^2 ≤ (inner ℂ f D).re
  rw [← mass_eq_norm,mass,← tsum_mul_left,← hReal.tsum_eq]
  exact ((hasSum_sq_mFourierCoeff f).summable.mul_left c).tsum_le_tsum hpoint hReal.summable

private theorem inner_mul_pair_re (f g z : ℂ) :
    (inner ℂ (f*z) (g*z)).re = Complex.normSq z*(conj f*g).re := by
  have h : conj (f*z)*(g*z) = (conj z*z)*(conj f*g) := by rw [map_mul]; ring
  rw [RCLike.inner_apply',h,← Complex.normSq_eq_conj_mul_self]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private theorem smooth_factor_phase_pairing_le (F : Cell → ℂ) (hF : SmoothPeriodicScalar F)
    {c : ℝ} (hphase : ∀ x, (conj (F x)*scalarMomentum 0 F x).re ≤ c*Complex.normSq (F x))
    (u : CellL2) :
    (inner ℂ (smoothL2Mul F hF u)
      (smoothL2Mul (scalarMomentum 0 F) (smooth_scalarMomentum hF 0) u)).re ≤
        c*‖smoothL2Mul F hF u‖^2 := by
  let v := smoothL2Mul F hF u
  let w := smoothL2Mul (scalarMomentum 0 F) (smooth_scalarMomentum hF 0) u
  change (inner ℂ v w).re ≤ c*‖v‖^2
  rw [← RCLike.re_eq_complex_re,norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,L2.inner_def,
    ← integral_re (L2.integrable_inner v w),← integral_re (L2.integrable_inner v v),← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner v w).re ((L2.integrable_inner v v).re.const_mul c)
  filter_upwards [continuousScalarL2Mul_ae ⟨F,hF.continuous⟩ u,
    continuousScalarL2Mul_ae ⟨scalarMomentum 0 F,(smooth_scalarMomentum hF 0).continuous⟩ u] with x hv hw
  change v x = F x*u x at hv
  change w x = scalarMomentum 0 F x*u x at hw
  change (inner ℂ (v x) (w x)).re ≤ c*(inner ℂ (v x) (v x)).re
  rw [hv,hw,inner_mul_pair_re,inner_mul_pair_re,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  exact (mul_le_mul_of_nonneg_left (hphase x) (Complex.normSq_nonneg _)).trans_eq (by ring)

/-- The sharp positive exterior bound follows from a smooth factor
with the polynomial phase bound, provided the factored state retains
its positive exterior support. -/
theorem axialAnticommutatorValue_lower_of_factor_positive
    (α : Cell → ℝ) (hα : Continuous α) (F : Cell → ℂ) (hF : SmoothPeriodicScalar F)
    (hfactor : ∀ x, α x = Complex.normSq (F x))
    {a : ℝ} (ha : ∀ x, a ≤ α x) (M N : ℕ) (hMN : M ≤ 2*(N+1))
    (hphase : ∀ x, (conj (F x)*scalarMomentum 0 F x).re ≤ (Real.pi*M)*Complex.normSq (F x))
    (L : formGraph 0 →L[ℂ] formGraph 0)
    (hL : GraphMultiplier 0 (smoothL2Mul F hF)
      (fun j => smoothL2Mul (scalarMomentum j F) (smooth_scalarMomentum hF j)) L)
    (u : formGraph 0) (hsupp : AxialL2SupportedOn (Ioi (N : ℤ)) (formGraphValue 0 (L u))) :
    (2*Real.pi*(2*((N : ℝ)+1)-M))*a*‖formGraphValue 0 u‖^2 ≤
      axialAnticommutatorValue (axialProfileMultiplier α hα) u := by
  let v := formGraphValue 0 (L u)
  let c := 2*Real.pi*(2*((N : ℝ)+1)-M)
  have hfloor : a*‖formGraphValue 0 u‖^2 ≤ ‖v‖^2 := by
    have h := axialProfileMultiplier_floor_of_pointwise hα ha (formGraphValue 0 u)
    rw [← inner_smoothL2Mul_factor α hα F hF hfactor,← RCLike.re_eq_complex_re,
      ← norm_sq_eq_re_inner (𝕜 := ℂ),← hL.value] at h
    exact h
  have hc : 0 ≤ c := by
    have h : (M : ℝ) ≤ 2*((N : ℝ)+1) := by exact_mod_cast hMN
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have hm := formGraph_axialMomentum_re_lower_positive hsupp
  have hp := smooth_factor_phase_pairing_le F hF hphase (formGraphValue 0 u)
  have hp' : (inner ℂ v (smoothL2Mul (scalarMomentum 0 F) (smooth_scalarMomentum hF 0)
      (formGraphValue 0 u))).re ≤ (Real.pi*M)*‖v‖^2 := by
    dsimp only [v]
    rw [hL.value]
    exact hp
  calc
    _ = c*(a*‖formGraphValue 0 u‖^2) := by dsimp only [c]; ring
    _ ≤ c*‖v‖^2 := mul_le_mul_of_nonneg_left hfloor hc
    _ ≤ _ := by
      rw [axialAnticommutatorValue_smooth_factor α hα F hF hfactor L hL u]
      change _ ≤ 2*(inner ℂ v (formGraphGrad 0 0 (L u))).re -
        2*(inner ℂ v (smoothL2Mul (scalarMomentum 0 F) (smooth_scalarMomentum hF 0)
          (formGraphValue 0 u))).re
      dsimp only [c]
      linarith only [hm,hp']

/-- Multiplication by a smooth factor with nonnegative axial Fourier
labels preserves the positive exterior support of a physical L² state. -/
theorem smoothL2Mul_positiveOuterSupport (F : Cell → ℂ) (hF : SmoothPeriodicScalar F)
    (hfreq : ∀ n : Index, n 0 < 0 → mFourierCoeff F n = 0)
    {N : ℕ} {u : CellL2} (hu : AxialL2SupportedOn (Ioi (N : ℤ)) u) :
    AxialL2SupportedOn (Ioi (N : ℤ)) (smoothL2Mul F hF u) := by
  intro m hm
  let L := (coefficientCLM m).comp (ContinuousLinearMap.apply ℂ CellL2 u)
  have hFsum := (hF.summable_fourierCoeff_of_lattice 4
    (fourierIndex_summable_real_norm_inv_pow 4 (by decide))).of_norm
  have h := L.hasSum (hasSum_fourierScalarL2Mul ⟨F,hF.continuous⟩ hFsum)
  change HasSum (fun n : Index => L (mFourierCoeff F n • characterL2Mul n)) (L (smoothL2Mul F hF)) at h
  have hzero (n : Index) : L (mFourierCoeff F n • characterL2Mul n) = 0 := by
    simp only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
      map_smul,smul_eq_mul,coefficientCLM_apply,characterL2Mul_coeff]
    by_cases hn : n 0 < 0
    · rw [hfreq n hn,zero_mul]
    · have hmn : (m-n) 0 ∉ Ioi (N : ℤ) := by
        change ¬ (N : ℤ) < m 0 at hm
        change ¬ (N : ℤ) < m 0-n 0
        omega
      rw [hu (m-n) hmn,mul_zero]
  have ht : L (smoothL2Mul F hF) = 0 := h.unique (by simpa only [hzero] using hasSum_zero)
  simpa only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,coefficientCLM_apply] using ht

/-- The sharp positive exterior bound when the axial factor is smooth
and has no negative axial Fourier modes. -/
theorem axialAnticommutatorValue_lower_of_smooth_positive_factor
    (α : Cell → ℝ) (hα : Continuous α) (F : Cell → ℂ) (hF : SmoothPeriodicScalar F)
    (hfactor : ∀ x, α x = Complex.normSq (F x))
    (hfreq : ∀ n : Index, n 0 < 0 → mFourierCoeff F n = 0)
    {a : ℝ} (ha : ∀ x, a ≤ α x) (M N : ℕ) (hMN : M ≤ 2*(N+1))
    (hphase : ∀ x, (conj (F x)*scalarMomentum 0 F x).re ≤ (Real.pi*M)*Complex.normSq (F x))
    (u : formGraph 0) (hsupp : AxialL2SupportedOn (Ioi (N : ℤ)) (formGraphValue 0 u)) :
    (2*Real.pi*(2*((N : ℝ)+1)-M))*a*‖formGraphValue 0 u‖^2 ≤
      axialAnticommutatorValue (axialProfileMultiplier α hα) u := by
  obtain ⟨L,hL⟩ := exists_smoothGraphMultiplier 0 F hF
  apply axialAnticommutatorValue_lower_of_factor_positive α hα F hF hfactor ha M N hMN hphase L hL u
  rw [hL.value]
  exact smoothL2Mul_positiveOuterSupport F hF hfreq hsupp

end PeriodicAcoustic.Class37
