import PeriodicAcoustic.Class41CirclePiecewiseMomentum
import PeriodicAcoustic.Class41CircleIntervalPullback

/-! A physical weak circle state has the right momentum after restricting
to a real interval and removing the real phase by a unimodular gauge. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace ENNReal Interval

namespace PeriodicAcoustic.Class41

local instance circleOnePosRestriction : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The local gauge that removes the real phase from the momentum. -/
def circleLocalGauge (β t : ℝ) : ℂ := Complex.exp (Complex.I*(β:ℂ)*(t:ℂ))

theorem circleLocalGauge_continuous (β : ℝ) : Continuous (circleLocalGauge β) := by
  unfold circleLocalGauge
  fun_prop

@[simp] theorem circleLocalGauge_norm (β t : ℝ) : ‖circleLocalGauge β t‖ = 1 := by
  simp [circleLocalGauge,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem circleLocalGauge_hasDerivAt (β t : ℝ) :
    HasDerivAt (circleLocalGauge β) (Complex.I*(β:ℂ)*circleLocalGauge β t) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I*(β:ℂ))).cexp
  change HasDerivAt (circleLocalGauge β)
    (circleLocalGauge β t*(Complex.I*(β:ℂ)*1)) t at h
  simpa only [mul_one,mul_comm (circleLocalGauge β t)] using h

private theorem fourier_mode_gauged_deriv (β t : ℝ) (n : ℤ) (c d : ℂ)
    (hd : d = ((2*Real.pi*(n:ℝ)+β : ℝ) : ℂ)*c) :
    HasDerivAt (fun s : ℝ => circleLocalGauge β s*(c • @fourier 1 n) (s : AddCircle (1 : ℝ)))
      (Complex.I*(circleLocalGauge β t*(d • @fourier 1 n) (t : AddCircle (1 : ℝ)))) t := by
  have h := (circleLocalGauge_hasDerivAt β t).mul
    ((hasDerivAt_fourier (1 : ℝ) n t).const_mul c)
  have he : (Complex.I*(β:ℂ)*circleLocalGauge β t)*(c*fourier n (t : AddCircle (1 : ℝ))) +
      circleLocalGauge β t*(c*(2*(Real.pi:ℂ)*Complex.I*(n:ℂ)/(1:ℂ)*
        fourier n (t : AddCircle (1 : ℝ)))) =
      Complex.I*(circleLocalGauge β t*(d*fourier n (t : AddCircle (1 : ℝ)))) := by
    rw [hd]
    push_cast
    ring
  change HasDerivAt (fun s : ℝ => circleLocalGauge β s*(c*fourier n (s : AddCircle (1 : ℝ))))
    _ t at h
  simpa only [ContinuousMap.smul_apply,smul_eq_mul,Complex.ofReal_one,he] using h

set_option maxHeartbeats 1400000 in
/-- Pairing the weighted L² derivative against a local Fourier mode gives
the two actual traces. The limit uses the uniform series for the value
and the L² series for the derivative. -/
theorem circleFourier_gauged_interval_boundary
    (β : ℝ) (f g : CircleFourierL2) (F : C(AddCircle (1 : ℝ),ℂ))
    (hF : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F = f)
    (hC : ∀ n : ℤ, fourierCoeff g n = ((2*Real.pi*(n:ℝ)+β : ℝ) : ℂ)*fourierCoeff f n)
    {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 1) (hac : a < c) (m : ℤ) :
    let T := c-a
    let w (t : ℝ) := fourier (-m) (t : AddCircle T)*circleLocalGauge β t
    let ω := 2*Real.pi*(m:ℝ)/T
    Complex.I*((∫ t in a..c, w t*g (t : AddCircle (1 : ℝ)))-
      (ω:ℂ)*(∫ t in a..c, w t*F (t : AddCircle (1 : ℝ)))) =
      w c*F (c : AddCircle (1 : ℝ))-w a*F (a : AddCircle (1 : ℝ)) := by
  dsimp only
  let T := c-a
  let hT : Fact (0 < T) := ⟨sub_pos.mpr hac⟩
  let w (t : ℝ) := fourier (-m) (t : AddCircle T)*circleLocalGauge β t
  let ω := 2*Real.pi*(m:ℝ)/T
  have hw : Continuous w :=
    ((map_continuous (fourier (-m))).comp (AddCircle.continuous_mk' T)).mul (circleLocalGauge_continuous β)
  have hW (t : ℝ) : ‖w t‖ ≤ 1 := by
    simp only [w,norm_mul,circleLocalGauge_norm,mul_one,fourier_apply,Circle.norm_coe,le_refl]
  let P : C(AddCircle (1 : ℝ),ℂ) →L[ℂ] CircleFourierL2 :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
  let J := circleFourier_segmentIntegralCLM a c w hw hW
  let fv (n : ℤ) := fourierCoeff f n • @fourier 1 n
  let gv (n : ℤ) := fourierCoeff g n • @fourier 1 n
  have hPf : HasSum (fun n => P (fv n)) f := by
    simpa only [fv,map_smul] using hasSum_fourier_series_L2 f
  have hPg : HasSum (fun n => P (gv n)) g := by
    simpa only [gv,map_smul] using hasSum_fourier_series_L2 g
  have hmoment : Summable (fun n : ℤ => ‖((2*Real.pi*(n:ℝ)+β : ℝ) : ℂ)*fourierCoeff f n‖^2) := by
    simpa only [← hC] using (hasSum_sq_fourierCoeff g).summable
  have habs := summable_norm_circleFourier_of_weighted_sq (fun n => fourierCoeff f n)
    (summable_circleFourier_weighted_sq_of_shiftedMomentum β _
      (hasSum_sq_fourierCoeff f).summable hmoment)
  have hFs : HasSum fv F :=
    ContinuousMap.hasSum_of_hasSum_Lp (summable_circleFourier_series _ habs) (hF.symm ▸ hPf)
  let Endpoints : C(AddCircle (1 : ℝ),ℂ) →L[ℂ] ℂ := w c • ContinuousMap.evalCLM ℂ (c : AddCircle (1 : ℝ)) -
    w a • ContinuousMap.evalCLM ℂ (a : AddCircle (1 : ℝ))
  have hsum := ((J.hasSum hPg).sub ((J.hasSum hPf).mul_left (ω:ℂ))).mul_left Complex.I
  have hends := Endpoints.hasSum hFs
  have hterm (n : ℤ) :
      Complex.I*(J (P (gv n))-(ω:ℂ)*J (P (fv n))) = Endpoints (fv n) := by
    dsimp only [J,P]
    rw [circleFourier_segmentIntegralCLM_apply_continuous a c w hw hW ha hc hac.le,
      circleFourier_segmentIntegralCLM_apply_continuous a c w hw hW ha hc hac.le]
    let A (t : ℝ) := circleLocalGauge β t*fv n (t : AddCircle (1 : ℝ))
    let B (t : ℝ) := circleLocalGauge β t*gv n (t : AddCircle (1 : ℝ))
    have hA : Continuous A := (circleLocalGauge_continuous β).mul
      ((map_continuous (fv n)).comp (AddCircle.continuous_mk' 1))
    have hB : Continuous B := (circleLocalGauge_continuous β).mul
      ((map_continuous (gv n)).comp (AddCircle.continuous_mk' 1))
    have h := interval_shiftedMomentum_fourierBoundary (T := T) hac.le 0 m A B
      hA.continuousOn (hB.intervalIntegrable a c) (fun t _ => by
        simp only [Complex.ofReal_zero,zero_mul,sub_zero,A,B,fv,gv]
        exact fourier_mode_gauged_deriv β t n _ _ (hC n))
    dsimp only at h
    simpa only [A,B,w,ω,Endpoints,mul_assoc,add_zero,sub_apply,
      smul_apply,smul_eq_mul,ContinuousMap.evalCLM_apply] using h
  have htotal := hsum.unique (hends.congr_fun hterm)
  change Complex.I*(J g-(ω:ℂ)*J f) = Endpoints F at htotal
  rw [← hF] at htotal
  dsimp only [J] at htotal
  rw [circleFourier_segmentIntegralCLM_apply a c w hw hW ha hc hac.le,
    circleFourier_segmentIntegralCLM_apply_continuous a c w hw hW ha hc hac.le] at htotal
  simpa only [Endpoints,sub_apply,smul_apply,smul_eq_mul,
    ContinuousMap.evalCLM_apply] using htotal

/-- Local gauge and circle normalization preserve physical mass after
multiplying back by the cell length. This applies to both components of
the graph. -/
theorem circleGaugedLift_mass {T : ℝ} [hT : Fact (0 < T)] (a β : ℝ) (u : ℝ → ℂ) :
    T*(∫ z : AddCircle T, ‖AddCircle.liftIoc T a (fun t => circleLocalGauge β t*u t) z‖^2
      ∂(@AddCircle.haarAddCircle T hT)) = ∫ t in a..a+T, ‖u t‖^2 := by
  let v := AddCircle.liftIoc T a (fun t => circleLocalGauge β t*u t)
  calc
    _ = ∫ z : AddCircle T, ‖v z‖^2 := by
      rw [AddCircle.volume_eq_smul_haarAddCircle,integral_smul_measure,
        ENNReal.toReal_ofReal hT.out.le,smul_eq_mul]
    _ = ∫ t in a..a+T, ‖v (t : AddCircle T)‖^2 :=
      (AddCircle.intervalIntegral_preimage T a (fun z => ‖v z‖^2)).symm
    _ = _ := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le (by linarith [hT.out])]
      apply Filter.Eventually.of_forall
      intro t ht
      simp only [v,AddCircle.liftIoc_coe_apply ht,norm_mul,circleLocalGauge_norm,one_mul]

/-- Restrict a physical shifted graph vector to a subinterval with zero
endpoint traces. Its gauged value has matching endpoints, and its
gauged momentum is the actual periodic weak momentum on that interval. -/
theorem circleFourier_restrict_gauged {T : ℝ} [hT : Fact (0 < T)]
    (a β : ℝ) (ha : 0 ≤ a) (hEnd : a+T ≤ 1) (f g : CircleFourierL2)
    (F : C(AddCircle (1 : ℝ),ℂ)) (hF : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ F = f)
    (hC : ∀ n : ℤ, fourierCoeff g n = ((2*Real.pi*(n:ℝ)+β : ℝ) : ℂ)*fourierCoeff f n)
    (h₀ : F (a : AddCircle (1 : ℝ)) = 0)
    (h₁ : F ((a+T : ℝ) : AddCircle (1 : ℝ)) = 0) :
    let U := AddCircle.liftIoc T a (fun t : ℝ => circleLocalGauge β t*F (t : AddCircle (1 : ℝ)))
    let V := AddCircle.liftIoc T a (fun t : ℝ => circleLocalGauge β t*g (t : AddCircle (1 : ℝ)))
    Continuous U ∧ MemLp V 2 (@AddCircle.haarAddCircle T hT) ∧
      ∀ n : ℤ, fourierCoeff V n = ((2*Real.pi*(n:ℝ)/T : ℝ) : ℂ)*fourierCoeff U n := by
  dsimp only
  let u (t : ℝ) := circleLocalGauge β t*F (t : AddCircle (1 : ℝ))
  let v (t : ℝ) := circleLocalGauge β t*g (t : AddCircle (1 : ℝ))
  have hu : Continuous u := (circleLocalGauge_continuous β).mul
    ((map_continuous F).comp (AddCircle.continuous_mk' 1))
  have hv : MemLp v 2 (volume.restrict (Ioc a (a+T))) := by
    have hφ := memLp_top_of_bound ((circleLocalGauge_continuous β).aestronglyMeasurable
      (μ := volume.restrict (Ioc a (a+T)))) 1
      (Filter.Eventually.of_forall fun t => (circleLocalGauge_norm β t).le)
    exact (circleFourier_restrict_memLp g ha hEnd).mul' hφ
  refine ⟨AddCircle.liftIoc_continuous (by simp only [h₀,h₁,mul_zero]) hu.continuousOn,
    hv.memLp_liftIoc.haarAddCircle,fun n => ?_⟩
  have hac : a < a+T := by linarith [hT.out]
  have hlen : a+T-a = T := by ring
  have hb := circleFourier_gauged_interval_boundary β f g F hF hC ha hEnd hac n
  dsimp only at hb
  rw [hlen,h₀,h₁,mul_zero,mul_zero,sub_self] at hb
  have hI := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left Complex.I_ne_zero)
  have hInt (w : ℝ → ℂ) :
      (∫ t in a..a+T, fourier (-n) (t : AddCircle T)*AddCircle.liftIoc T a w (t : AddCircle T)) =
        ∫ t in a..a+T, fourier (-n) (t : AddCircle T)*w t := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hac.le]
    apply Filter.Eventually.of_forall
    intro t ht
    rw [AddCircle.liftIoc_coe_apply ht]
  rw [fourierCoeff_eq_intervalIntegral _ _ a,fourierCoeff_eq_intervalIntegral _ _ a]
  simp only [Complex.real_smul,smul_eq_mul]
  change ((1/T : ℝ) : ℂ)*(∫ t in a..a+T, fourier (-n) (t : AddCircle T)*
      AddCircle.liftIoc T a v (t : AddCircle T)) = _
  rw [hInt v,hInt u]
  simp only [v,u,← mul_assoc] at *
  rw [hI]
  ring

end PeriodicAcoustic.Class41
