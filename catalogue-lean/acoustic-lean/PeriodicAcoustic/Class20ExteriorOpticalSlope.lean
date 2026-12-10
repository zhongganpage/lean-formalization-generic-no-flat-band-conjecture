import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Smooth interpolation of the effective imaginary slope takes place
only where the needed real signed optical gap is strict. -/

noncomputable section

open MeasureTheory Filter
open scoped Interval Topology

namespace PeriodicAcoustic.Class20

private def opticalBlend (θ a b : ℝ) : ℝ := (1-θ)*a+θ*b

private theorem opticalBlend_zero (a b : ℝ) : opticalBlend 0 a b = a := by simp [opticalBlend]
private theorem opticalBlend_one (a b : ℝ) : opticalBlend 1 a b = b := by simp [opticalBlend]

private theorem lt_opticalBlend {θ a b s : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (ha : s < a) (hb : s < b) : s < opticalBlend θ a b := by
  have h : min a b ≤ opticalBlend θ a b := by
    dsimp [opticalBlend]
    calc
      min a b = (1-θ)*min a b+θ*min a b := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ)
  exact (lt_min ha hb).trans_le h

private theorem opticalBlend_lt {θ a b s : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (ha : a < s) (hb : b < s) : opticalBlend θ a b < s := by
  have h : opticalBlend θ a b ≤ max a b := by
    dsimp [opticalBlend]
    calc
      _ ≤ (1-θ)*max a b+θ*max a b :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ)
      _ = _ := by ring
  exact h.trans_lt (max_lt ha hb)

private def lowSwitch (K J : ℝ) := Real.smoothTransition (4*K*J-1)
private def midSwitch (κ J : ℝ) := Real.smoothTransition (8*(J-1)/κ-1)
private def highSwitch (κ J : ℝ) := Real.smoothTransition (κ*J/2-1)

/-- Effective imaginary slope. The transitions interpolate between
the constant, centered Riccati and normalized optical slopes. -/
def layeredExteriorOpticalSlope (κ K J v : ℝ) : ℝ :=
  opticalBlend (highSwitch κ J)
    (opticalBlend (midSwitch κ J)
      (opticalBlend (lowSwitch K J) 1 (1+v-J)) (v/J)) 1

private theorem midSwitch_eq_zero {κ J : ℝ} (hκ : 0 < κ) (h : 8*(J-1) ≤ κ) :
    midSwitch κ J = 0 := by
  unfold midSwitch
  apply Real.smoothTransition.zero_of_nonpos
  exact sub_nonpos.mpr ((div_le_iff₀ hκ).mpr (by simpa using h))

private theorem midSwitch_eq_one {κ J : ℝ} (hκ : 0 < κ) (h : κ ≤ 4*(J-1)) :
    midSwitch κ J = 1 := by
  unfold midSwitch
  apply Real.smoothTransition.one_of_one_le
  have he : 2 ≤ 8*(J-1)/κ := (le_div_iff₀ hκ).mpr (by linarith)
  linarith

private theorem highSwitch_eq_zero {κ J : ℝ} (h : κ*J ≤ 2) :
    highSwitch κ J = 0 := by
  exact Real.smoothTransition.zero_of_nonpos (by linarith : κ*J/2-1 ≤ 0)

private theorem lowSwitch_eq_one {K J : ℝ} (h : 1/2 ≤ K*J) :
    lowSwitch K J = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith : 1 ≤ 4*K*J-1)

/-- At and near the characteristic oval, the exterior construction is
exactly the centered Riccati slope. -/
theorem layeredExteriorOpticalSlope_eq_centered {κ K J v : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hK : 1 ≤ K)
    (hNear : |J-1| ≤ κ/8) :
    layeredExteriorOpticalSlope κ K J v = 1+v-J := by
  obtain ⟨hL,hU⟩ := abs_le.mp hNear
  have hJ : 0 ≤ J := by linarith
  have hKJ := mul_le_mul_of_nonneg_right hK hJ
  have hκJ := mul_le_mul_of_nonneg_right hκ₁ hJ
  rw [layeredExteriorOpticalSlope,highSwitch_eq_zero (by linarith : κ*J ≤ 2),
    midSwitch_eq_zero hκ (by linarith),lowSwitch_eq_one (by linarith)]
  simp only [opticalBlend_zero,opticalBlend_one]

/-- Below the oval the interpolated imaginary slope exceeds the local
optical root. -/
theorem lt_layeredExteriorOpticalSlope_below {κ K J v : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hJ₀ : 0 ≤ J) (hJ : J < 1)
    (hUpper : v ≤ K*J) :
    v < layeredExteriorOpticalSlope κ K J v := by
  have hκJ := mul_le_mul_of_nonneg_right hκ₁ hJ₀
  rw [layeredExteriorOpticalSlope,highSwitch_eq_zero (by linarith : κ*J ≤ 2),
    midSwitch_eq_zero hκ (by linarith)]
  simp only [opticalBlend_zero]
  by_cases h : 1/2 ≤ K*J
  · rw [lowSwitch_eq_one h,opticalBlend_one]
    linarith
  · exact lt_opticalBlend (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      (by linarith) (by linarith)

/-- Above the oval the interpolated imaginary slope lies strictly
between zero and the local optical root. -/
theorem layeredExteriorOpticalSlope_pos_lt_above {κ K J v : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hK : 1 ≤ K) (hJ : 1 < J)
    (hLower : κ*J ≤ v) :
    0 < layeredExteriorOpticalSlope κ K J v ∧ layeredExteriorOpticalSlope κ K J v < v := by
  have hJ₀ : 0 < J := zero_lt_one.trans hJ
  have hv : 0 < v := (mul_pos hκ hJ₀).trans_le hLower
  have hKJ := mul_le_mul_of_nonneg_right hK hJ₀.le
  have hκJ := mul_le_mul_of_nonneg_right hκ₁ hJ₀.le
  have hNorm₀ : 0 < v/J := div_pos hv hJ₀
  have hNormv : v/J < v := (div_lt_iff₀ hJ₀).mpr (by nlinarith [mul_pos hv (sub_pos.mpr hJ)])
  unfold layeredExteriorOpticalSlope
  rw [lowSwitch_eq_one (by linarith),opticalBlend_one]
  by_cases hMid : κ ≤ 4*(J-1)
  · rw [midSwitch_eq_one hκ hMid,opticalBlend_one]
    by_cases hFar : κ*J ≤ 2
    · rw [highSwitch_eq_zero hFar,opticalBlend_zero]
      exact ⟨hNorm₀,hNormv⟩
    · exact ⟨lt_opticalBlend (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        hNorm₀ zero_lt_one,
        opticalBlend_lt (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
          hNormv (by linarith)⟩
  · have h0 : 0 < 1+v-J := by nlinarith [mul_pos hκ (sub_pos.mpr hJ)]
    have h1 : 1+v-J < v := by linarith
    rw [highSwitch_eq_zero (by linarith : κ*J ≤ 2),opticalBlend_zero]
    exact ⟨lt_opticalBlend (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) h0 hNorm₀,
      opticalBlend_lt (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) h1 hNormv⟩

private theorem integral_opticalBlend (θ : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfMean : (∫ t in (0 : ℝ)..1, f t) = 1) (hgMean : (∫ t in (0 : ℝ)..1, g t) = 1) :
    (∫ t in (0 : ℝ)..1, opticalBlend θ (f t) (g t)) = 1 := by
  unfold opticalBlend
  have hF : Continuous (fun t : ℝ => (1-θ)*f t) := continuous_const.mul hf
  have hG : Continuous (fun t : ℝ => θ*g t) := continuous_const.mul hg
  rw [intervalIntegral.integral_add (hF.intervalIntegrable 0 1) (hG.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hfMean,hgMean]
  ring

/-- The exterior slope keeps axial average one throughout all three
transitions. -/
theorem integral_layeredExteriorOpticalSlope (κ K : ℝ) {J : ℝ} (hJ : 0 < J)
    {v : ℝ → ℝ} (hv : Continuous v) (hMean : (∫ t in (0 : ℝ)..1, v t) = J) :
    (∫ t in (0 : ℝ)..1, layeredExteriorOpticalSlope κ K J (v t)) = 1 := by
  let C (t : ℝ) := 1+v t-J
  let N (t : ℝ) := v t/J
  have hC : Continuous C := (continuous_const.add hv).sub continuous_const
  have hN : Continuous N := hv.div_const _
  have hOne : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
  have hCM : (∫ t in (0 : ℝ)..1, C t) = 1 := by
    unfold C
    have hA : Continuous (fun t => 1+v t) := continuous_const.add hv
    rw [intervalIntegral.integral_sub (hA.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_add intervalIntegrable_const (hv.intervalIntegrable 0 1),hMean,hOne]
    simp
  have hNM : (∫ t in (0 : ℝ)..1, N t) = 1 := by
    simp only [N,div_eq_inv_mul,intervalIntegral.integral_const_mul,hMean,
      inv_mul_cancel₀ hJ.ne']
  let L (t : ℝ) := opticalBlend (lowSwitch K J) 1 (C t)
  let F (t : ℝ) := opticalBlend (midSwitch κ J) (L t) (N t)
  have hL : Continuous L := by dsimp [L,opticalBlend]; fun_prop
  have hF : Continuous F := by dsimp [F,opticalBlend]; fun_prop
  have hLM : (∫ t in (0 : ℝ)..1, L t) = 1 :=
    integral_opticalBlend _ continuous_const hC hOne hCM
  have hFM : (∫ t in (0 : ℝ)..1, F t) = 1 :=
    integral_opticalBlend _ hL hN hLM hNM
  exact integral_opticalBlend _ hF continuous_const hFM hOne

/-- The high-side slope returns to the free constant once the optical
lower bound is sufficiently large. -/
theorem layeredExteriorOpticalSlope_eq_one_high {κ K J v : ℝ} (h : 4 ≤ κ*J) :
    layeredExteriorOpticalSlope κ K J v = 1 := by
  have hs : highSwitch κ J = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ κ*J/2-1)
  rw [layeredExteriorOpticalSlope,hs,opticalBlend_one]

/-- On the nonzero momentum domain every cutoff and every slope is
smooth jointly in the average and pointwise root. -/
theorem contDiffAt_layeredExteriorOpticalSlope (κ K : ℝ) (p : ℝ × ℝ)
    {n : ℕ∞} (hJ : p.1 ≠ 0) :
    ContDiffAt ℝ n (fun z : ℝ × ℝ => layeredExteriorOpticalSlope κ K z.1 z.2) p := by
  unfold layeredExteriorOpticalSlope opticalBlend lowSwitch midSwitch highSwitch
  fun_prop (disch := assumption)


/-- The small-momentum portion of the exterior slope is constant. -/
theorem layeredExteriorOpticalSlope_eq_one_low {κ K J v : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hJ : J ≤ 1) (hSmall : 4*K*J ≤ 1) :
    layeredExteriorOpticalSlope κ K J v = 1 := by
  have hlow : lowSwitch K J = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hSmall)
  have hκJ := mul_le_mul_of_nonneg_left hJ hκ.le
  rw [layeredExteriorOpticalSlope,highSwitch_eq_zero (by linarith : κ*J ≤ 2),
    midSwitch_eq_zero hκ (by linarith),hlow]
  simp only [opticalBlend_zero]

/-- The normalization singularity at J = 0 is outside the support of
its cutoff, so the fully interpolated slope is continuous there. -/
theorem continuous_layeredExteriorOpticalSlope {κ K : ℝ}
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hK : 1 ≤ K) :
    Continuous (fun z : ℝ × ℝ => layeredExteriorOpticalSlope κ K z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : z.1 = 0
  · have hK₀ : 0 < K := zero_lt_one.trans_le hK
    have hr : 0 < 1/(4*K) := by positivity
    have hr₁ : 1/(4*K) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hNear : ∀ᶠ y : ℝ × ℝ in 𝓝 z, y.1 < 1/(4*K) :=
      continuous_fst.continuousAt.tendsto.eventually_lt_const (by rwa [h])
    have he : (fun _ : ℝ × ℝ => (1 : ℝ)) =ᶠ[𝓝 z]
        (fun y => layeredExteriorOpticalSlope κ K y.1 y.2) := by
      filter_upwards [hNear] with y hy
      have hy' := (lt_div_iff₀ (by positivity : 0 < 4*K)).mp hy
      exact (layeredExteriorOpticalSlope_eq_one_low hκ hκ₁ (hy.le.trans hr₁) (by linarith)).symm
    change Tendsto (fun y : ℝ × ℝ => layeredExteriorOpticalSlope κ K y.1 y.2)
      (𝓝 z) (𝓝 (layeredExteriorOpticalSlope κ K z.1 z.2))
    rw [layeredExteriorOpticalSlope_eq_one_low hκ hκ₁ (by simp [h]) (by simp [h])]
    exact tendsto_const_nhds.congr' he
  · exact (contDiffAt_layeredExteriorOpticalSlope (n := 1) κ K z h).continuousAt


end PeriodicAcoustic.Class20
