import PeriodicAcoustic.Class44LowEnergyRankAverage
import PeriodicAcoustic.Class44LowEnergyRankCircle
import PeriodicAcoustic.Class44LowEnergyRankGraphLift
import PeriodicAcoustic.Class44LowEnergyRankPaddedLift

/-! The full variable-coefficient physical channel shell is bounded
by the measurable fixed-optical trial rank. -/

noncomputable section

open MeasureTheory Module Set UnitAddTorus
open scoped BigOperators ContDiff ENNReal InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1200000 in
/-- Every multiplicity in the physical padded shell is retained by
the fixed optical graph normalization and the strict trial count. -/
theorem paddedChannelShell_finrank_le_opticalStrictWindowTrialRank
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {d a : ℝ} (hd : 0 ≤ d) (ha : 0 < a)
    (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a)
    (b : TransversePhase) {E L : ℝ} (hL : 0 ≤ L) (hhi : E+L < d*(2*Real.pi)^2) (m : ℤ) :
    let G := layeredTransverseMatrix B 0 F
    let A := stationaryField (fun _ => d) G 0
    let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
    let hs := stationaryField_symmetric (fun _ => d) G 0 hGsym
    let k := linkedPhase b 0 0
    let F' (z : ℝ) := F (z : UnitAddCircle)
    let B' (z : ℝ) := B (z : UnitAddCircle)
    let per (V : UnitAddCircle → ℝ) : Function.Periodic (fun z : ℝ => V (z : UnitAddCircle)) 1 :=
      fun z => by simp only [AddCircle.coe_add,AddCircle.coe_period,add_zero]
    let S := layeredLowOpticalScale F'
    let W := layeredLowCircleCorrection F' hFs (per F) (fun z => hFpos z)
    let U := layeredLowCircleB F' B' hFs (per F) (fun z => hFpos z)
    let hW := layeredLowCircleCorrection_continuous F' hFs (per F) (fun z => hFpos z)
    let hU := layeredLowCircleB_continuous F' B' hFs hBs (per F) (per B) (fun z => hFpos z)
    finrank ℂ (physicalChannelShell A hA a ha hell hs k (E-L) (E+L) m) ≤
      shiftedCircleStrictWindowTrialRank 1 (S*E-(S*L+1)) (S*E+(S*L+1)) W U hW hU
        (2*Real.pi*(m:ℝ)+b 0,b 1) := by
  let G := layeredTransverseMatrix B 0 F
  let A := stationaryField (fun _ => d) G 0
  let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
  let hs := stationaryField_symmetric (fun _ => d) G 0 hGsym
  let k := linkedPhase b 0 0
  let F' (z : ℝ) := F (z : UnitAddCircle)
  let B' (z : ℝ) := B (z : UnitAddCircle)
  let per (V : UnitAddCircle → ℝ) : Function.Periodic (fun z : ℝ => V (z : UnitAddCircle)) 1 :=
    fun z => by simp only [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  let S := layeredLowOpticalScale F'
  let W := layeredLowCircleCorrection F' hFs (per F) (fun z => hFpos z)
  let U := layeredLowCircleB F' B' hFs (per F) (fun z => hFpos z)
  let hW := layeredLowCircleCorrection_continuous F' hFs (per F) (fun z => hFpos z)
  let hU := layeredLowCircleB_continuous F' B' hFs hBs (per F) (per B) (fun z => hFpos z)
  have hS : 0 < S := layeredLowOpticalScale_pos F' hFs.continuous (fun z => hFpos z)
  let q := 2*Real.pi*(m:ℝ)+k 1
  let V := fun z : UnitAddCircle => q^2*B z
  let hV : Continuous V := continuous_const.mul hB
  let Q := shiftedCircleQuadratic (β := k 2) 1 (q^2) W U hW hU
  let Raw (x : ShiftedCircleGraph (k 2)) :=
    (inner ℂ (shiftedCircleMomentum (k 2) x) (layeredCirclePotential F hF (shiftedCircleMomentum (k 2) x)) +
      inner ℂ (shiftedCircleValue (k 2) x) (layeredCirclePotential V hV (shiftedCircleValue (k 2) x))).re
  let J := paddedCirclePhysicalGraphLift k m
  let c := (Real.sqrt S)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hS)
  have hc2 : c^2 = 1/S := by
    dsimp only [c]
    rw [inv_pow,Real.sq_sqrt hS.le,one_div]
  have hcS : S*c^2 = 1 := by
    rw [hc2]
    field_simp
  obtain ⟨T,hTM,hTQ⟩ := exists_layeredLow_circleGraph_normalized F B hF hB hFs hBs hFpos q (k 2)
  let lift : ShiftedCircleGraph (k 2) →ₗ[ℂ] formGraph k := (c:ℂ) • J.comp T.symm.toLinearMap
  have hJ : Function.Injective J := paddedCirclePhysicalGraphLift_injective k m
  have hLift : Function.Injective lift := by
    intro u v h
    change (c:ℂ) • J (T.symm u) = (c:ℂ) • J (T.symm v) at h
    have hc' : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have h' := congrArg (fun x : formGraph k => (c:ℂ)⁻¹ • x) h
    simp only [smul_smul,inv_mul_cancel₀ hc',one_smul] at h'
    exact T.symm.injective (hJ h')
  have hCover : physicalChannelShell A hA a ha hell hs k (E-L) (E+L) m ≤
      ((formGraphValue k).toLinearMap.comp lift).range := by
    intro x hx
    obtain ⟨u,hu⟩ := paddedChannelShell_le_range_paddedCirclePhysicalGraphLift G hG hGsym
      hG₀ hd ha hell b hhi m hx
    refine ⟨T ((Real.sqrt S:ℂ) • u),?_⟩
    change formGraphValue k ((c:ℂ) • J (T.symm (T ((Real.sqrt S:ℂ) • u)))) = x
    rw [LinearEquiv.symm_apply_apply,map_smul J,smul_smul,← Complex.ofReal_mul]
    rw [show c*Real.sqrt S = 1 from inv_mul_cancel₀ (Real.sqrt_pos.mpr hS).ne',
      Complex.ofReal_one,one_smul]
    exact hu
  have hRawQ (x : ShiftedCircleGraph (k 2)) :
      Raw x = (weakForm A (formGraphEquiv k (J x)) (formGraphEquiv k (J x))).re := by
    let u := (paddedChannelGraphEquiv k m).symm x
    have he : paddedChannelGraphEquiv k m u = x := LinearEquiv.apply_symm_apply _ _
    have hw := paddedChannelGraphEquiv_layered_weakForm B F hB hF d (k := k) (by rfl) m u u
    dsimp only at hw
    rw [he] at hw
    exact (congrArg Complex.re hw).symm
  have hRawM (x : ShiftedCircleGraph (k 2)) :
      shiftedCircleMass x = ‖formGraphValue k (J x)‖^2 := by
    let u := (paddedChannelGraphEquiv k m).symm x
    have he : paddedChannelGraphEquiv k m u = x := LinearEquiv.apply_symm_apply _ _
    have h := paddedChannelGraphEquiv_inner k m u u
    rw [he] at h
    change ‖shiftedCircleValue (k 2) x‖^2 = ‖formGraphValue k u.val‖^2
    simpa only [← norm_sq_eq_re_inner (𝕜 := ℂ)] using congrArg (@RCLike.re ℂ _) h
  have hRawQmul (y : ShiftedCircleGraph (k 2)) : Raw ((c:ℂ) • y) = c^2*Raw y := by
    simp only [Raw,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.add_re,
      Complex.re_ofReal_mul]
    ring
  have hQ (x : ShiftedCircleGraph (k 2)) :
      Q x = S*(weakForm A (formGraphEquiv k (lift x)) (formGraphEquiv k (lift x))).re := by
    have ht := hTQ (T.symm x)
    rw [LinearEquiv.apply_symm_apply] at ht
    have hsMul := hRawQmul (T.symm x)
    have hJmul : J ((c:ℂ) • T.symm x) = lift x := map_smul J _ _
    rw [hRawQ, hJmul] at hsMul
    change Q x = Raw (T.symm x) at ht
    rw [ht,hsMul,← mul_assoc,hcS,one_mul]
  have hM (x : ShiftedCircleGraph (k 2)) : shiftedCircleMass x = ‖formGraphValue k (lift x)‖^2 := by
    have h := hTM (T.symm x)
    rw [LinearEquiv.apply_symm_apply] at h
    change shiftedCircleMass x = ‖formGraphValue k ((c:ℂ) • J (T.symm x))‖^2
    rw [h,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← hRawM,hc2]
  have h₁ : k 1 = b 0 := by
    change linkedPhase b 0 0 ((0 : Fin 2).succ) = b 0
    rw [linkedPhase,Fin.cases_succ]
    simp
  have h₂ : k 2 = b 1 := by
    change linkedPhase b 0 0 ((1 : Fin 2).succ) = b 1
    rw [linkedPhase,Fin.cases_succ]
    simp
  have hSL : 0 ≤ S*L := mul_nonneg hS.le hL
  have hRank := finrank_physicalChannelShell_le_strictTrialCount_gap_of_graphLift
    (eLo := S*E-(S*L+1)) (eHi := S*(E+L)) (cutoff := S*E+(S*L+1)) A hA a ha hell
    (stationary_layered_passiveInvariant_first B 0 F d) hs k (E-L) (E+L) m
    lift hLift hCover Q shiftedCircleMass hS hQ hM
    (by linarith only [mul_sub S E L]) le_rfl
    (by linarith only [mul_add S E L,hSL]) (by linarith only [mul_add S E L])
    (bddAbove_shiftedCircle_strictTrialDimensions zero_lt_one _ _ W U hW hU)
    (bddAbove_shiftedCircle_closedTrialDimensions zero_lt_one _ _ W U hW hU)
    (bddAbove_shiftedCircle_strictTrialDimensions zero_lt_one _ _ W U hW hU)
  dsimp only [Q,q] at hRank
  rw [h₁,h₂] at hRank
  exact hRank

set_option maxHeartbeats 1200000 in
/-- The physical low-energy rank average holds in the full phase box,
uniformly in the admissible axial padding and in the shell center. -/
theorem exists_lowEnergy_paddedChannelShell_rankAverage_bound
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j =
      layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤
      ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {A L D wmin W bmin bmax : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hwmin : 0 < wmin) (hW : 0 ≤ W) (hbmin : 0 < bmin) (hbmax : 0 ≤ bmax)
    (hBmin : ∀ z, bmin ≤ B z) (hBmax : ∀ z, B z ≤ bmax) :
    ∃ K ≥ 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ E w : ℝ,
      E ≤ A*(N:ℝ)^2 → wmin*N ≤ |w| → |w| ≤ W*N →
      ∀ (d a : ℝ), 0 ≤ d → ∀ (ha : 0 < a)
        (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a),
        E+L < d*(2*Real.pi)^2 →
        let G := layeredTransverseMatrix B 0 F
        let F := stationaryField (fun _ => d) G 0
        let hF := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
        let hs := stationaryField_symmetric (fun _ => d) G 0 hGsym
        let p := 2*Real.pi
        let J := {q : ℝ | |q+w/2| ≤ (D*(N:ℝ)^(1/5:ℝ))*Real.sqrt (E+L+1)/N}
        let r (z : ℝ × ℝ) (m : ℤ) : ℝ≥0∞ :=
          if z.1+p*(m:ℝ) ∈ J then
            (finrank ℂ (physicalChannelShell F hF a ha hell hs (linkedPhase ![z.1,z.2] 0 0)
              (E-L) (E+L) m) : ℝ≥0∞)
          else 0
        (∫⁻ z : ℝ × ℝ, ∑' m : ℤ, r z m
          ∂((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)))) ≤
          ENNReal.ofReal (K*(N:ℝ)^(2/3 : ℝ)/N) := by
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp only [p]; positivity
  let F' (z : ℝ) := F (z : UnitAddCircle)
  let B' (z : ℝ) := B (z : UnitAddCircle)
  let per (V : UnitAddCircle → ℝ) : Function.Periodic (fun z : ℝ => V (z : UnitAddCircle)) 1 :=
    fun z => by simp only [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  let S := layeredLowOpticalScale F'
  have hS : 0 < S := layeredLowOpticalScale_pos F' hFs.continuous (fun z => hFpos z)
  let V := layeredLowCircleCorrection F' hFs (per F) (fun z => hFpos z)
  let U := layeredLowCircleB F' B' hFs (per F) (fun z => hFpos z)
  let hV := layeredLowCircleCorrection_continuous F' hFs (per F) (fun z => hFpos z)
  let hU := layeredLowCircleB_continuous F' B' hFs hBs (per F) (per B) (fun z => hFpos z)
  have hVs := layeredLowCircleCorrection_smooth_lift F' hFs (per F) (fun z => hFpos z)
  have hUs := layeredLowCircleB_smooth_lift F' B' hFs hBs (per F) (per B) (fun z => hFpos z)
  have hUBounds := layeredLowCircleB_bounds F' B' hFs (per F) (per B) (fun z => hFpos z)
    (fun z : ℝ => ⟨hBmin z,hBmax z⟩)
  obtain ⟨K,hK,N₀,hN₀,hAvg⟩ := exists_lowEnergy_shiftedCircle_rankAverage_bound
    1 S zero_lt_one hS V U hV hU hVs hUs hA hL hD hwmin hW (mul_pos hS hbmin)
      (mul_nonneg hS.le hbmax) (fun z => (hUBounds z).1) (fun z => (hUBounds z).2) hp
  refine ⟨K,hK,N₀,hN₀,?_⟩
  intro N hN E w hE hlo hhi d a hd ha hell hPad
  have hApprox := hAvg N hN E w hE hlo hhi
  refine (lintegral_mono fun z => ?_).trans hApprox
  apply ENNReal.tsum_le_tsum
  intro m
  let J := {q : ℝ | |q+w/2| ≤ (D*(N:ℝ)^(1/5:ℝ))*Real.sqrt (E+L+1)/N}
  dsimp only
  by_cases hz : z.1+p*(m:ℝ) ∈ J
  · rw [ite_eq_left hz, indicator_of_mem (show (z.1+p*(m:ℝ),z.2) ∈ {x : ℝ × ℝ | x.1 ∈ J} from hz)]
    norm_cast
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_comm z.1]
      using paddedChannelShell_finrank_le_opticalStrictWindowTrialRank
        B F hB hF hBs hFs hFpos hG hGsym hG₀ hd ha hell ![z.1,z.2] hL hPad m
  · rw [ite_eq_right hz, indicator_of_notMem (show (z.1+p*(m:ℝ),z.2) ∉ {x : ℝ × ℝ | x.1 ∈ J} from hz)]

end PeriodicAcoustic.Class44
