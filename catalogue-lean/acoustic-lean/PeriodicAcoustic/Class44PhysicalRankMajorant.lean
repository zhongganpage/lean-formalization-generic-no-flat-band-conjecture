import PeriodicAcoustic.Class44HighEnergyRankPhysical
import PeriodicAcoustic.Class44LowEnergyRankLayered
import PeriodicAcoustic.Class44TotalRankCount
import PeriodicAcoustic.Class44TotalRankMajorant
import PeriodicAcoustic.Class41EnergyPhaseJoint
import PeriodicAcoustic.Class41LowEnergyOptical

/-! The total source rank uses the fixed optical trial count away
from zero momentum and the physical free-band comparison near zero. -/

noncomputable section

open MeasureTheory Set UnitAddTorus Module
open scoped ContDiff BigOperators ENNReal

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class41 Class43

private theorem liftedCircle_periodic (V : UnitAddCircle → ℝ) :
    Function.Periodic (fun z : ℝ => V (z : UnitAddCircle)) 1 :=
  fun z => by simp only [AddCircle.coe_add,AddCircle.coe_period,add_zero]

set_option maxHeartbeats 1500000 in
/-- Physical source ranks admit a common measurable envelope with
uniform phase average, independent of admissible axial padding. Both
the fixed optical trial count and the central free-band estimate
control the actual physical fibre. -/
theorem exists_uniform_layeredPhysicalRank_majorant
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmin Bmax Flo Fhi L : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmin : 0 < Bmin) (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax) (hL : 0 ≤ L)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j)) :
    let p := 2*Real.pi
    let G := layeredTransverseMatrix B 0 F
    let A (d : ℝ) := stationaryField (fun _ => d) G 0
    let hA (d : ℝ) := continuous_boundedField (stationaryField_continuous
      (fun _ => d) G 0 continuous_const hG)
    let hs (d : ℝ) := stationaryField_symmetric (fun _ => d) G 0 hGsym
    let Rank (E : ℝ) (b : TransversePhase) (m : ℤ) (d a : ℝ) (ha : 0 < a)
        (hell : RealElliptic (A d) a) :=
      finrank ℂ (physicalChannelShell (A d) (hA d) a ha hell (hs d)
        (linkedPhase b 0 0) (E-L) (E+L) m)
    ∃ (R : ℝ → ℝ × ℝ → ℝ≥0∞) (C : ℝ), 0 ≤ C ∧ (∀ E, Measurable (R E)) ∧
      (∀ E ≥ 0, ∀ (b : TransversePhase), b 1 ∈ Ioc 0 p →
        ∀ (m : ℤ) (d : ℝ), 0 ≤ d → ∀ (a : ℝ) (ha : 0 < a) (hell : RealElliptic (A d) a),
          E+L < d*p^2 → (Rank E b m d a ha hell : ℝ≥0∞) ≤ R E (b 0+p*(m:ℝ),b 1)) ∧
      (∀ E ≥ 0, (∫⁻ b : ℝ × ℝ, ∑' n : ℤ, R E (b.1+p*(n:ℝ),b.2)
        ∂((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)))) ≤ ENNReal.ofReal C) := by
  classical
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp only [p]; positivity
  let G := layeredTransverseMatrix B 0 F
  let A (d : ℝ) := stationaryField (fun _ => d) G 0
  let hA (d : ℝ) := continuous_boundedField (stationaryField_continuous
    (fun _ => d) G 0 continuous_const hG)
  let hs (d : ℝ) := stationaryField_symmetric (fun _ => d) G 0 hGsym
  let Rank (E : ℝ) (b : TransversePhase) (m : ℤ) (d a : ℝ) (ha : 0 < a)
      (hell : RealElliptic (A d) a) :=
    finrank ℂ (physicalChannelShell (A d) (hA d) a ha hell (hs d)
      (linkedPhase b 0 0) (E-L) (E+L) m)
  let F' (z : ℝ) := F (z : UnitAddCircle)
  let B' (z : ℝ) := B (z : UnitAddCircle)
  let hFpos (z : ℝ) := hFlo.trans_le (hFbounds (z : UnitAddCircle)).1
  let μ := layeredLowOpticalScale F'
  have hμ : 0 < μ := layeredLowOpticalScale_pos F' hFs.continuous hFpos
  let W := layeredLowCircleCorrection F' hFs (liftedCircle_periodic F) hFpos
  let U := layeredLowCircleB F' B' hFs (liftedCircle_periodic F) hFpos
  let hW := layeredLowCircleCorrection_continuous F' hFs (liftedCircle_periodic F) hFpos
  let hU := layeredLowCircleB_continuous F' B' hFs hBs
    (liftedCircle_periodic F) (liftedCircle_periodic B) hFpos
  have hUbd (z : UnitAddCircle) : μ*Bmin ≤ U z ∧ U z ≤ μ*Bmax :=
    layeredLowCircleB_bounds F' B' hFs (liftedCircle_periodic F) (liftedCircle_periodic B) hFpos
      (fun x => hBbounds (x : UnitAddCircle)) z
  have hSlope : 0 < μ*Bmin := mul_pos hμ hBmin
  have hU₀ (z : UnitAddCircle) : 0 ≤ U z := hSlope.le.trans (hUbd z).1
  let aW := -‖(⟨W,hW⟩ : C(UnitAddCircle,ℝ))‖
  have hWmin (z : UnitAddCircle) : aW ≤ W z :=
    (abs_le.mp ((⟨W,hW⟩ : C(UnitAddCircle,ℝ)).norm_coe_le_norm z)).1
  let width := μ*L+1
  have hWidth : 0 ≤ width := by dsimp only [width]; positivity
  obtain ⟨M,hM,hCap⟩ := exists_uniform_shiftedCircle_upperCount_le_sqrtEnergy
    (v := width) zero_lt_one hμ.le W U hW hU hWmin hU₀
  let Q (x : ℝ × ℝ) := shiftedCircleQuadratic (β := x.2) 1 (x.1^2) W U hW hU
  let lower (E : ℝ) (x : ℝ × ℝ) := strictTrialCount (Q x) shiftedCircleMass (μ*E-width)
  let upper (E : ℝ) (x : ℝ × ℝ) := strictTrialCount (Q x) shiftedCircleMass (μ*E+width)
  have hlu (E : ℝ) : Measurable (lower E) :=
    measurable_shiftedCircle_strictTrialCount zero_lt_one _ W U hW hU
  have huu (E : ℝ) : Measurable (upper E) :=
    measurable_shiftedCircle_strictTrialCount zero_lt_one _ W U hW hU
  let ranks (E : ℝ) (x : ℝ × ℝ) : Set ℕ := {r |
    ∃ (b : TransversePhase) (m : ℤ) (d : ℝ) (_hd : 0 ≤ d)
      (a : ℝ) (ha : 0 < a) (hell : RealElliptic (A d) a),
      E+L < d*p^2 ∧ (b 0+p*(m:ℝ),b 1) = x ∧ r = Rank E b m d a ha hell}
  let rank (E : ℝ) (x : ℝ × ℝ) := sSup (ranks E x)
  have hRanks (E : ℝ) (x : ℝ × ℝ) (r : ℕ) (hr : r ∈ ranks E x) :
      r ≤ upper E x-lower E x := by
    obtain ⟨b,m,d,hd,a,ha,hell,hPad,hx,hr⟩ := hr
    rw [← hx,hr]
    have hTrial := paddedChannelShell_finrank_le_opticalStrictWindowTrialRank B F hB hF hBs hFs
      (fun z => hFlo.trans_le (hFbounds z).1) hG hGsym hG₀ hd ha hell b hL hPad m
    dsimp only at hTrial
    rw [add_comm (2*Real.pi*(m:ℝ)) (b 0)] at hTrial
    exact hTrial
  have hBdd (E : ℝ) (x : ℝ × ℝ) : BddAbove (ranks E x) :=
    ⟨_,fun _ hr => hRanks E x _ hr⟩
  have hRank (E : ℝ) (x : ℝ × ℝ) : rank E x ≤ upper E x-lower E x := by
    by_cases hx : (ranks E x).Nonempty
    · exact csSup_le hx (fun _ hr => hRanks E x _ hr)
    · simp [rank,Set.not_nonempty_iff_eq_empty.mp hx]
  have hBpos : 0 < Bmax := hBmin.trans_le ((hBbounds 0).1.trans (hBbounds 0).2)
  have hB₀ (z : UnitAddCircle) : 0 ≤ B z := hBmin.le.trans (hBbounds z).1
  have hFhi : 0 < Fhi := hFlo.trans_le ((hFbounds 0).1.trans (hFbounds 0).2)
  obtain ⟨K,hK,hBand⟩ := exists_layeredEnergy_physicalRank_le_freeBand F B hF hB hFs hBs
    hFlo hFbounds hBpos hB₀ (fun z => (hBbounds z).2) hL hG hGsym hG₀
  let E₀ := max 1 (4*Fhi*K)
  have hE₀ : 1 ≤ E₀ := le_max_left _ _
  let c := Real.sqrt (1/(4*Bmax))
  have hc : 0 < c := by dsimp only [c]; positivity
  have hcB : c^2*Bmax = 1/4 := by
    dsimp only [c]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hCentral (E q : ℝ) (hE : E₀ ≤ E)
      (hq : q ∈ Icc (-(c*Real.sqrt (E+1))) (c*Real.sqrt (E+1))) :
      q^2*Bmax ≤ E/2 := by
    have hE' : 1 ≤ E := hE₀.trans hE
    have hAbs : |q| ≤ c*Real.sqrt (E+1) := abs_le.mpr hq
    have hSq := (sq_le_sq₀ (abs_nonneg q) (show 0 ≤ c*Real.sqrt (E+1) by positivity)).2 hAbs
    rw [sq_abs,mul_pow,Real.sq_sqrt (show 0 ≤ E+1 by linarith only [hE'])] at hSq
    calc
      _ ≤ c^2*(E+1)*Bmax := mul_le_mul_of_nonneg_right hSq hBpos.le
      _ = (E+1)/4 := by rw [mul_right_comm (c^2),hcB]; ring
      _ ≤ _ := by linarith only [hE']
  let level (E q : ℝ) := E*opticalLength F' (layeredEnergyWeight B' (q^2/E))^2
  let free (E : ℝ) (x : ℝ × ℝ) := ∑' n : ℤ,
    (squaredBand (level E x.1) K).indicator (fun _ => (1 : ℝ≥0∞)) (x.2+p*(n:ℝ))
  have hFree (E : ℝ) : Measurable (free E) :=
    measurable_foldedSquaredBandCount (level E)
      (continuous_layeredEnergyOpticalLevel F' B' E hFs.continuous hBs.continuous
        (fun z => (hFpos z).ne')).measurable p K
  have hFreeDom (E : ℝ) (hE : E₀ ≤ E) (q : ℝ)
      (hq : q ∈ Icc (-(c*Real.sqrt (E+1))) (c*Real.sqrt (E+1))) (b₂ : ℝ) :
      (rank E (q,b₂) : ℝ≥0∞) ≤ free E (q,b₂) := by
    have hEpos : 0 < E := zero_lt_one.trans_le (hE₀.trans hE)
    by_cases hNonempty : (ranks E (q,b₂)).Nonempty
    · obtain ⟨b,m,d,hd,a,ha,hell,hPad,hx,hr⟩ :=
        Nat.sSup_mem hNonempty (hBdd E (q,b₂))
      have hq' : b 0+p*(m:ℝ) = q := congrArg Prod.fst hx
      have hb₂ : b 1 = b₂ := congrArg Prod.snd hx
      have hqBounds : (b 0+2*Real.pi*(m:ℝ))^2*Bmax ≤ E/2 := by
        change (b 0+p*(m:ℝ))^2*Bmax ≤ E/2
        rw [hq']
        exact hCentral E q hE hq
      obtain ⟨S,hSr,hS⟩ := hBand E hEpos b m hqBounds d hd a ha hell hPad
      change rank E (q,b₂) = Rank E b m d a ha hell at hr
      rw [hr]
      apply natCast_le_foldedFreeBandCount_of_finset S hSr
      simpa only [level,p,← hq',← hb₂] using hS
    · simp [rank,Set.not_nonempty_iff_eq_empty.mp hNonempty]
  let K' := 4*K*Real.sqrt Fhi
  have hK' : 0 ≤ K' := by dsimp only [K']; positivity
  have hHigh (E : ℝ) (hE : E₀ ≤ E) (q : ℝ)
      (hq : q ∈ Icc (-(c*Real.sqrt (E+1))) (c*Real.sqrt (E+1))) :
      (∫⁻ b₂ in Ioc 0 p, free E (q,b₂)) ≤ ENNReal.ofReal (K'/Real.sqrt E) := by
    have hEpos : 0 < E := zero_lt_one.trans_le (hE₀.trans hE)
    have hEL : 4*Fhi*K ≤ E := (le_max_right _ _).trans hE
    have hFreeBound := lintegral_layeredEnergy_freeBandCount_le (q := q) F' B' hFs.continuous
      hBs.continuous hFlo (fun z => hFbounds (z : UnitAddCircle))
      (fun z => hB₀ (z : UnitAddCircle)) (fun z => (hBbounds (z : UnitAddCircle)).2)
      hp hK.le hEpos (hCentral E q hE hq) hEL
    have hSqrt : Real.sqrt (E/(4*Fhi)) = Real.sqrt E/(2*Real.sqrt Fhi) := by
      rw [Real.sqrt_div hEpos.le,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
    refine hFreeBound.trans_eq ?_
    rw [hSqrt,div_div_eq_mul_div]
    congr 1
    dsimp only [K']
    ring
  obtain ⟨R,C,hC,hR,hDom,hInt⟩ := exists_uniform_foldedRank_majorant_of_trialBounds
    hp hSlope hc hWidth hM hK' hE₀ rank free hFree lower upper hlu huu
    (fun E _ b _ q => hRank E (q,b)) (fun E hE b _ q => hCap E hE q b)
    (fun E _ _ _ _ _ hGap => strictTrialCount_shiftedCircle_le_of_rise
      zero_lt_one hSlope (by dsimp only [width]; linarith only [hWidth]) W U hW hU
      (fun z => (hUbd z).1) (fun z => (hUbd z).2) (by linarith only [hGap]))
    (fun E hE q hq b₂ _ => hFreeDom E hE q hq b₂) hHigh
  refine ⟨R,C,hC,hR,?_,hInt⟩
  intro E hE b hb m d hd a ha hell hPad
  have hMem : Rank E b m d a ha hell ∈ ranks E (b 0+p*(m:ℝ),b 1) :=
    ⟨b,m,d,hd,a,ha,hell,hPad,rfl,rfl⟩
  have hLe : Rank E b m d a ha hell ≤ rank E (b 0+p*(m:ℝ),b 1) :=
    le_csSup (hBdd E (b 0+p*(m:ℝ),b 1)) hMem
  exact (by exact_mod_cast hLe : (Rank E b m d a ha hell : ℝ≥0∞) ≤
    (rank E (b 0+p*(m:ℝ),b 1) : ℝ≥0∞)).trans (hDom E hE (b 1) hb (b 0+p*(m:ℝ)))

end PeriodicAcoustic.Class44
