import PeriodicAcoustic.Class44AxialRowAverageSmooth
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth axial division of complex entries that vanish on the
transverse slice. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class47

private abbrev PhasePlane := ℝ × ℝ

private def axialPart (f : PhasePlane → ℂ) (x : PhasePlane) : ℂ :=
  fderiv ℝ f x (1,0)

private def axialSegment (z : PhasePlane × ℝ) : PhasePlane :=
  (z.2*z.1.1,z.1.2)

private theorem axialSegment_smooth : ContDiff ℝ ∞ axialSegment :=
  (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk (contDiff_snd.comp contDiff_fst)

private def axialDivision (f : PhasePlane → ℂ) (x : PhasePlane) : ℂ :=
  ∫ t in (0:ℝ)..1, axialPart f (axialSegment (x,t))

private theorem axialPart_contDiff {f : PhasePlane → ℂ} {n : ℕ}
    (hf : ContDiff ℝ (n+1 : ℕ) f) : ContDiff ℝ n (axialPart f) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem axialDivision_contDiff {f : PhasePlane → ℂ} {n : ℕ}
    (hf : ContDiff ℝ (n+1 : ℕ) f) : ContDiff ℝ n (axialDivision f) := by
  have h := Class44.contDiff_weightedAxialInterval (fun _ => (1:ℂ)) continuous_const
    ((axialPart_contDiff hf).comp (axialSegment_smooth.of_le (by simp)))
  change ContDiff ℝ n (fun x : PhasePlane => ∫ t in (0:ℝ)..1, axialPart f (axialSegment (x,t)))
  simpa only [one_mul,Function.comp_def] using h

private theorem axialDivision_eq_sub {f : PhasePlane → ℂ}
    (hf : ContDiff ℝ 1 f) (s η : ℝ) :
    f (s,η)-f (0,η) = (s:ℂ)*axialDivision f (s,η) := by
  have hLine (t : ℝ) : HasDerivAt (fun r : ℝ => (r*s,η)) (s,0) t :=
    by simpa only [id_eq,one_mul] using
      ((hasDerivAt_id t).mul_const s).prodMk (hasDerivAt_const t η)
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ => f (r*s,η))
      ((s:ℂ)*axialPart f (t*s,η)) t := by
    have h := ((hf.differentiable one_ne_zero (t*s,η)).hasFDerivAt.comp_hasDerivAt t (hLine t))
    have heq : (s, (0:ℝ)) = s • ((1,0):PhasePlane) := by simp
    simpa only [Function.comp_def,heq,map_smul,Complex.real_smul,axialPart] using h
  have hc : Continuous (fun t : ℝ => (s:ℂ)*axialPart f (t*s,η)) :=
    continuous_const.mul ((axialPart_contDiff (n := 0) hf).continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => hd t) (hc.intervalIntegrable _ _)
  rw [zero_mul,one_mul,intervalIntegral.integral_const_mul] at hFTC
  exact hFTC.symm

private theorem axialDivision_on_slice (f : PhasePlane → ℂ) (η : ℝ) :
    axialDivision f (0,η) = axialPart f (0,η) := by
  simp only [axialDivision,axialSegment,mul_zero,
    intervalIntegral.integral_const,sub_zero,one_smul]

/-- A globally smooth entry can be divided by the axial variable after
subtracting its value on the transverse slice. -/
theorem exists_axial_smooth_division {f : PhasePlane → ℂ} {n : ℕ}
    (hf : ContDiff ℝ (n+1 : ℕ) f) :
    ∃ U : PhasePlane → ℂ, ContDiff ℝ n U ∧
      (∀ x, f x-f (0,x.2) = (x.1:ℂ)*U x) ∧
      ∀ η, U (0,η) = fderiv ℝ f (0,η) (1,0) := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast (Nat.succ_pos n))
  exact ⟨axialDivision f,axialDivision_contDiff hf,
    fun x => axialDivision_eq_sub hf₁ x.1 x.2,axialDivision_on_slice f⟩


private theorem eventuallyEq_contDiff_global {f : PhasePlane → ℂ} {n : ℕ}
    (hf : ContDiffAt ℝ n f (0,0)) :
    ∃ g : PhasePlane → ℂ, ContDiff ℝ n g ∧ g =ᶠ[𝓝 (0,0)] f := by
  let e := toEuclidean (E := PhasePlane)
  let c := e (0,0)
  let F := f ∘ e.symm
  have hF : ContDiffAt ℝ n F c := by
    apply ContDiffAt.comp
    · simpa only [c,ContinuousLinearEquiv.symm_apply_apply] using hf
    · exact e.symm.contDiff.contDiffAt
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hF.eventually (by simp))
  let b : ContDiffBump c := ⟨r/4,r/2,by positivity,by linarith⟩
  let G := fun y => b y • F y
  have hG : ContDiff ℝ n G := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ closedBall c (r/2)
    · have hIn : y ∈ ball c r :=
        closedBall_subset_ball (half_lt_self hr) hy
      exact (b.contDiff.contDiffAt).smul (hball hIn)
    · have hZ : G =ᶠ[𝓝 y] (fun _ => (0:ℂ)) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
        have hz' : b.rOut ≤ dist z c :=
          (not_le.mp (show ¬ dist z c ≤ r/2 from hz)).le
        simp only [G,b.zero_of_le_dist hz',zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hZ
  refine ⟨G ∘ e,hG.comp e.contDiff,?_⟩
  filter_upwards [(e.continuous.continuousAt.tendsto).eventually b.eventuallyEq_one] with x hx
  simp only [Function.comp_apply,G,hx,one_smul,F,ContinuousLinearEquiv.symm_apply_apply,Pi.one_apply]

private theorem transverseSlice_tendsto :
    Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 (0,0)) := by
  exact tendsto_const_nhds.prodMk_nhds tendsto_id

/-- Local smooth division along a vanishing transverse slice. The
divided function at points on that slice agrees with the axial
directional derivative. -/
theorem exists_local_axial_division {f : PhasePlane → ℂ} {n : ℕ}
    (hf : ContDiffAt ℝ (n+1 : ℕ) f (0,0))
    (hvanish : ∀ᶠ η : ℝ in 𝓝 0, f (0,η) = 0) :
    ∃ U : PhasePlane → ℂ, ContDiff ℝ n U ∧
      (∀ᶠ x : PhasePlane in 𝓝 (0,0), f x = (x.1:ℂ)*U x) ∧
      ∀ᶠ η : ℝ in 𝓝 0, U (0,η) = fderiv ℝ f (0,η) (1,0) := by
  obtain ⟨g,hg,hgf⟩ := eventuallyEq_contDiff_global hf
  obtain ⟨U,hU,hDiv,hDer⟩ := exists_axial_smooth_division hg
  have hT : Tendsto Prod.snd (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 0) := continuous_snd.continuousAt
  refine ⟨U,hU,?_,?_⟩
  · filter_upwards [hgf,hT.eventually (transverseSlice_tendsto.eventually hgf),hT.eventually hvanish]
        with x hx hxAxis hz
    simpa only [Filter.EventuallyEq,Function.comp_apply,hx,hxAxis,hz,sub_zero] using hDiv x
  · filter_upwards [transverseSlice_tendsto.eventually hgf.eventuallyEq_nhds] with η hη
    rw [hDer,hη.fderiv_eq]

/-- Two successive local divisions give the quadratic axial factor of
the lower Schur block. -/
theorem exists_local_axial_square_division {f : PhasePlane → ℂ} {n : ℕ}
    (hf : ContDiffAt ℝ (n+2 : ℕ) f (0,0))
    (hvanish : ∀ᶠ η : ℝ in 𝓝 0, f (0,η) = 0)
    (hDerivative : ∀ᶠ η : ℝ in 𝓝 0, fderiv ℝ f (0,η) (1,0) = 0) :
    ∃ W : PhasePlane → ℂ, ContDiff ℝ n W ∧
      ∀ᶠ x : PhasePlane in 𝓝 (0,0), f x = (x.1:ℂ)^2*W x := by
  obtain ⟨U,hU,hEq,hAxis⟩ := exists_local_axial_division (n := n+1) hf hvanish
  have hU₀ : ∀ᶠ η : ℝ in 𝓝 0, U (0,η) = 0 := by
    filter_upwards [hAxis,hDerivative] with η hη hD
    exact hη.trans hD
  obtain ⟨W,hW,hDiv,_⟩ := exists_local_axial_division hU.contDiffAt hU₀
  refine ⟨W,hW,?_⟩
  filter_upwards [hEq,hDiv] with x hx hUx
  rw [hx,hUx,pow_two,mul_assoc]

/-- Form of the square division with the axial derivative stated as
the derivative of the real axial line. -/
theorem exists_local_axial_square_division_of_line_deriv {f : PhasePlane → ℂ} {n : ℕ}
    (hf : ContDiffAt ℝ (n+2 : ℕ) f (0,0))
    (hvanish : ∀ᶠ η : ℝ in 𝓝 0, f (0,η) = 0)
    (hDerivative : ∀ᶠ η : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ => f (s,η)) 0 0) :
    ∃ W : PhasePlane → ℂ, ContDiff ℝ n W ∧
      ∀ᶠ x : PhasePlane in 𝓝 (0,0), f x = (x.1:ℂ)^2*W x := by
  apply exists_local_axial_square_division hf hvanish
  have hFinite (m : ℕ) : (m : WithTop ℕ∞) ≠ ∞ := by simp
  filter_upwards [hDerivative,transverseSlice_tendsto.eventually (hf.eventually (hFinite (n+2)))]
    with η hD hF
  have hP : HasDerivAt (fun s : ℝ => (s,η)) (1,0) 0 :=
    by simpa only [id_eq] using (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 η)
  have hF' := (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hP
  exact hF'.unique hD

end PeriodicAcoustic.Class47
