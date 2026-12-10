import PeriodicAcoustic.Class39OpticalFourierTransfer

/-! Uniform transverse modal convergence passes through the fixed axial
chart, the product-rule correction, and each joint Fourier coefficient. -/

noncomputable section

set_option maxHeartbeats 1700000

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class39

open Class37 Class43
attribute [local instance] circleHaarMeasureSpace
local instance opticalModeCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem uniform_zero_of_optical_linear_bound {ι X Y : Type*}
    (l : Filter ι) (u v : ι → X → ℂ) (w : ι → Y → ℂ)
    (hu : TendstoUniformly u 0 l) (hv : TendstoUniformly v 0 l)
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hw : ∀ i y, ∃ x, ‖w i y‖ ≤ B*‖u i x‖+D*‖v i x‖) :
    TendstoUniformly w 0 l := by
  simp only [Metric.tendstoUniformly_iff,Pi.zero_apply,dist_zero_left] at hu hv ⊢
  intro ε hε
  let δ := ε/(B+D+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hu δ hδ,hv δ hδ] with i hui hvi
  intro y
  obtain ⟨x,hx⟩ := hw i y
  calc
    ‖w i y‖ ≤ _ := hx
    _ ≤ B*δ+D*δ := add_le_add (mul_le_mul_of_nonneg_left (hui x).le hB)
      (mul_le_mul_of_nonneg_left (hvi x).le hD)
    _ = (B+D)*δ := by ring
    _ < ε := by
      dsimp only [δ]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0 < B+D+1)).mpr
      nlinarith only [hε]

private theorem optical_real_weight_bound (w : ℝ → ℝ) (hw : Continuous w) :
    ∃ B > 0, ∀ s ∈ Icc (0 : ℝ) 1, |w s| ≤ B := by
  obtain ⟨B,hB,h⟩ := (isCompact_Icc.image hw).isBounded.exists_pos_norm_le
  exact ⟨B,hB,fun s hs => by simpa only [Real.norm_eq_abs] using h _ (mem_image_of_mem _ hs)⟩

/-- Uniform convergence of one transverse mode and its axial derivative
passes to the corresponding mode in the transformed axial coefficient. -/
theorem axialOpticalTransportedProfile_uniform_mode_zero
    {ι : Type*} (l : Filter ι) {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J)
    (hJ : ∀ x : Phase, J (torusProjection x) = j (x 0))
    (hj : ContDiff ℝ ∞ j) (hjpos : ∀ t, 0 < j t)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    (q : TransverseIndex)
    (h0 : TendstoUniformly (fun i s => opticalTransverseSliceCoeff (α i) s q) 0 l)
    (h1 : TendstoUniformly (fun i s => opticalTransverseSliceCoeff (realCoordinateDeriv 0 (α i)) s q) 0 l) :
    let a (i : ι) := axialOpticalTransportedProfile D.ψ J (α i)
    TendstoUniformly (fun i s => opticalTransverseSliceCoeff (a i) s q) 0 l ∧
      TendstoUniformly (fun i s => opticalTransverseSliceCoeff (realCoordinateDeriv 0 (a i)) s q) 0 l := by
  dsimp only
  let p (s : ℝ) := (j (C.map.symm s))^2
  let c (s : ℝ) := 2*j (C.map.symm s)*deriv j (C.map.symm s)*(j (C.map.symm s))⁻¹
  let d (s : ℝ) := (j (C.map.symm s))^2*(j (C.map.symm s))⁻¹
  have hcj := hj.continuous.comp C.map.symm.continuous
  have hcj' := (hj.continuous_deriv (by simp)).comp C.map.symm.continuous
  have hi := hcj.inv₀ (fun s => (hjpos (C.map.symm s)).ne')
  obtain ⟨B₀,hB₀,hp⟩ := optical_real_weight_bound p (hcj.pow 2)
  obtain ⟨B₁,hB₁,hc⟩ := optical_real_weight_bound c (((continuous_const.mul hcj).mul hcj').mul hi)
  obtain ⟨B₂,hB₂,hd⟩ := optical_real_weight_bound d ((hcj.pow 2).mul hi)
  constructor
  · apply uniform_zero_of_optical_linear_bound l _ _ _ h0 h1 hB₀.le (le_refl (0 : ℝ))
    intro i s
    obtain ⟨v,hv,rfl⟩ := AddCircle.eq_coe_Ico s
    refine ⟨(C.map.symm v : UnitAddCircle),?_⟩
    rw [axialOpticalTransportedProfile_transverseSliceCoeff D hJ (α i),norm_mul,
      Complex.norm_real,Real.norm_eq_abs,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_right (hp v (Ico_subset_Icc_self hv)) (norm_nonneg _)
  · apply uniform_zero_of_optical_linear_bound l _ _ _ h0 h1 hB₁.le hB₂.le
    intro i s
    obtain ⟨v,hv,rfl⟩ := AddCircle.eq_coe_Ico s
    refine ⟨(C.map.symm v : UnitAddCircle),?_⟩
    rw [axialOpticalTransportedProfile_axialDeriv_transverseSliceCoeff D hJ
      (hj.differentiable (by simp)) hjpos (α i) (hα i)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_right (hc v (Ico_subset_Icc_self hv)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hd v (Ico_subset_Icc_self hv)) (norm_nonneg _))

private theorem continuous_axialCirclePoint_product :
    Continuous (fun p : UnitAddCircle × TransverseCell => axialCirclePoint p.1 p.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (continuous_apply j).comp continuous_snd

private theorem continuous_axial_realDeriv {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) :
    SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 u x : ℂ)) :=
  coordinateDeriv_ofReal u hu 0 ▸ hu.coordinateDerivative 0

private theorem compact_circle_real_weight_bound (w : UnitAddCircle → ℝ) (hw : Continuous w) :
    ∃ B > 0, ∀ s, |w s| ≤ B := by
  obtain ⟨B,hB,h⟩ := (isCompact_univ.image hw).isBounded.exists_pos_norm_le
  exact ⟨B,hB,fun s => by
    simpa only [Real.norm_eq_abs] using h _ (mem_image_of_mem _ (mem_univ s))⟩

/-- The product-rule correction preserves uniform convergence of a fixed
transverse mode when the first axial derivative converges as well. -/
theorem axialDensityCorrection_uniform_mode_zero {ι : Type*} (l : Filter ι)
    (a : ι → Cell → ℝ) (ha : ∀ i, SmoothPeriodicScalar (fun x => (a i x : ℂ)))
    (f : Cell → ℝ) (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hax : DependsOnlyOnAxial f) (hfpos : ∀ x, 0 < f x) (q : TransverseIndex)
    (h0 : TendstoUniformly (fun i s => opticalTransverseSliceCoeff (a i) s q) 0 l)
    (h1 : TendstoUniformly (fun i s => opticalTransverseSliceCoeff (realCoordinateDeriv 0 (a i)) s q) 0 l) :
    TendstoUniformly (fun i s => opticalTransverseSliceCoeff (axialDensityCorrection (a i) f) s q) 0 l := by
  let x (s : UnitAddCircle) := axialCirclePoint s (0 : TransverseCell)
  have hx : Continuous x := continuous_axialCirclePoint_product.comp (continuous_id.prodMk continuous_const)
  let w₁ (s : UnitAddCircle) := realCoordinateDeriv 0 f (x s)/f (x s)
  let w₂ (s : UnitAddCircle) := realCoordinateDeriv 0 (realCoordinateDeriv 0 f) (x s)/f (x s)
  have hfc : Continuous f := Complex.continuous_re.comp hf.continuous
  have hd₁ : Continuous (realCoordinateDeriv 0 f) :=
    Complex.continuous_re.comp (continuous_axial_realDeriv hf).continuous
  have hd₂ : Continuous (realCoordinateDeriv 0 (realCoordinateDeriv 0 f)) :=
    Complex.continuous_re.comp (continuous_axial_realDeriv (continuous_axial_realDeriv hf)).continuous
  obtain ⟨B₁,hB₁,h₁⟩ := compact_circle_real_weight_bound w₁
    ((hd₁.comp hx).div (hfc.comp hx) (fun s => (hfpos (x s)).ne'))
  obtain ⟨B₂,hB₂,h₂⟩ := compact_circle_real_weight_bound w₂
    ((hd₂.comp hx).div (hfc.comp hx) (fun s => (hfpos (x s)).ne'))
  apply uniform_zero_of_optical_linear_bound l _ _ _ h1 h0 hB₁.le hB₂.le
  intro i s
  refine ⟨s,?_⟩
  rw [axialDensityCorrection_transverseSliceCoeff (a i) f (ha i) hax s q]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right (h₁ s) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (h₂ s) (norm_nonneg _))

/-- The joint Fourier coefficient is obtained by first extracting the
transverse coefficient and then applying the ordinary axial Fourier transform. -/
theorem mFourierCoeff_eq_opticalTransverseSliceCoeff
    (u : Cell → ℝ) (hu : Continuous u) (n : ℤ) (q : TransverseIndex) :
    mFourierCoeff (fun x => (u x : ℂ)) (Fin.cases n q) =
      fourierCoeff (fun s : UnitAddCircle => opticalTransverseSliceCoeff u s q) n := by
  let χ := mFourier (-(Fin.cases n q : Index))
  let F (x : Cell) := χ x*(u x : ℂ)
  have hF : Continuous F := χ.continuous.mul (Complex.continuous_ofReal.comp hu)
  have hFi : Integrable F := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprod : Integrable (Function.uncurry (fun s y => F (axialCirclePoint s y)))
      ((volume : Measure UnitAddCircle).prod (volume : Measure TransverseCell)) :=
    (hF.comp continuous_axialCirclePoint_product).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hchar (s : UnitAddCircle) (y : TransverseCell) :
      χ (axialCirclePoint s y) = fourier (-n) s*mFourier (-q) y := by
    have hn : -(Fin.cases n q : Index) = Fin.cases (-n) (-q) := by
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    simp only [χ,hn,mFourier,ContinuousMap.coe_mk,Fin.prod_univ_succ,Fin.cases_zero,
      Fin.cases_succ,axialCirclePoint]
  change (∫ x : Cell, F x) = _
  rw [integral_axialCirclePoint F hFi,← integral_integral_swap hprod]
  unfold fourierCoeff
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  change (∫ y : TransverseCell, F (axialCirclePoint s y)) =
    fourier (-n) s * opticalTransverseSliceCoeff u s q
  simp_rw [show ∀ y : TransverseCell,
    F (axialCirclePoint s y) = fourier (-n) s*(mFourier (-q) y*(u (axialCirclePoint s y) : ℂ)) by
      intro y; dsimp only [F]; rw [hchar,mul_assoc],integral_const_mul]
  rfl

/-- Uniform smallness of a transverse slice mode bounds the joint Fourier
coefficient at every axial frequency. -/
theorem norm_jointFourierCoeff_le_of_opticalSlice_bound
    (u : Cell → ℝ) (hu : Continuous u) (n : ℤ) (q : TransverseIndex) {ε : ℝ}
    (hε : ∀ s : UnitAddCircle, ‖opticalTransverseSliceCoeff u s q‖ ≤ ε) :
    ‖mFourierCoeff (fun x => (u x : ℂ)) (Fin.cases n q)‖ ≤ ε := by
  rw [mFourierCoeff_eq_opticalTransverseSliceCoeff u hu n q,fourierCoeff]
  have hh := norm_integral_le_of_norm_le_const (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (C := ε) (f := fun s => fourier (-n) s • opticalTransverseSliceCoeff u s q)
    (Eventually.of_forall fun s => by
      rw [norm_smul,show ‖fourier (-n) s‖ = 1 from by rw [fourier_apply,Circle.norm_coe],one_mul]
      exact hε s)
  simpa only [probReal_univ,mul_one] using hh

theorem tendsto_jointFourierCoeff_zero_of_uniform_opticalSlice
    {ι : Type*} (l : Filter ι) (u : ι → Cell → ℝ) (hu : ∀ i, Continuous (u i)) (n : ℤ) (q : TransverseIndex)
    (h : TendstoUniformly (fun i s => opticalTransverseSliceCoeff (u i) s q) 0 l) :
    Tendsto (fun i => mFourierCoeff (fun x => (u i x : ℂ)) (Fin.cases n q)) l (𝓝 0) := by
  simp only [Metric.tendstoUniformly_iff,Pi.zero_apply,dist_zero_left] at h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (ε/2) (by positivity)] with i hi
  rw [dist_zero_right]
  exact (norm_jointFourierCoeff_le_of_opticalSlice_bound (u i) (hu i) n q (fun s => (hi s).le)).trans_lt (by linarith)

/-- The source's uniform transverse mode convergence for both the profile
difference and its first axial derivative gives joint Fourier convergence
of the actual principal and scalar corrections after the optical change. -/
theorem fixedAxialOptical_corrections_joint_fourier_tendsto_zero
    {ι : Type*} (l : Filter ι) (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀)
    (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    (q : TransverseIndex)
    (h0 : TendstoUniformly (fun i s => opticalTransverseSliceCoeff (α i-axialProfile a₀) s q) 0 l)
    (h1 : TendstoUniformly
      (fun i s => opticalTransverseSliceCoeff (realCoordinateDeriv 0 (α i-axialProfile a₀)) s q) 0 l)
    (n : ℤ) :
    let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let f := axialOpticalHalfDensity D.ψ J
    let d (i : ι) := axialOpticalTransportedProfile D.ψ J (α i-axialProfile a₀)
    let U (i : ι) := axialDensityCorrection (d i) f
    Tendsto (fun i => mFourierCoeff (fun x => (d i x : ℂ)) (Fin.cases n q)) l (𝓝 0) ∧
      Tendsto (fun i => mFourierCoeff (fun x => (U i x : ℂ)) (Fin.cases n q)) l (𝓝 0) := by
  dsimp only
  let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let f := axialOpticalHalfDensity D.ψ J
  let β (i : ι) := α i-axialProfile a₀
  let d (i : ι) := axialOpticalTransportedProfile D.ψ J (β i)
  have hJper : Function.Periodic j 1 := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hJsm : ContDiff ℝ ∞ j :=
    opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hJpos : ∀ t, 0 < j t :=
    opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJlift := axialProfile_lift j hJper
  have hJsmooth := axialProfile_smooth j hJper hJsm
  have hJpositive := axialProfile_positive j hJpos
  have hβ (i : ι) : SmoothPeriodicScalar (fun x => (β i x : ℂ)) := by
    simp only [β,Pi.sub_apply,Complex.ofReal_sub]
    exact (hα i).sub (Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀))
  have hd (i : ι) : SmoothPeriodicScalar (fun x => (d i x : ℂ)) :=
    axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J (β i) hJsmooth (hβ i)
  have hf := axialOpticalHalfDensity_smooth D.ψ D.smooth_inverse J hJsmooth hJpositive
  have hfpos := axialOpticalHalfDensity_pos D.ψ J hJpositive
  have hax := axialOpticalHalfDensity_axial D hJlift hJper
  obtain ⟨hd₀,hd₁⟩ := axialOpticalTransportedProfile_uniform_mode_zero l D hJlift hJsm hJpos β hβ q h0 h1
  have hU := axialDensityCorrection_uniform_mode_zero l d hd f hf hax hfpos q hd₀ hd₁
  exact ⟨tendsto_jointFourierCoeff_zero_of_uniform_opticalSlice l d
    (fun i => Complex.continuous_re.comp (hd i).continuous) n q hd₀,
    tendsto_jointFourierCoeff_zero_of_uniform_opticalSlice l (fun i => axialDensityCorrection (d i) f)
      (fun i => Complex.continuous_re.comp (axialDensityCorrection_smooth _ f (hd i) hf hfpos).continuous)
      n q hU⟩

end PeriodicAcoustic.Class39

