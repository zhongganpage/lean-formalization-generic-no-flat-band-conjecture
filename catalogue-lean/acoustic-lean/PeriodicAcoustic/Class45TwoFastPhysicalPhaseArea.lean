import PeriodicAcoustic.Class45DangerousPhaseArea

/-! A single exceptional phase budget for the actual tilted shell, valid
on both sides of the energy split at the compensated dangerous radius. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff ENNReal BigOperators

namespace PeriodicAcoustic.Class45

open Class35 Class37 Class38 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1500000 in
/-- The actual mixed layered shell has a dangerous-channel phase area
bounded uniformly in the physical energy and the axial padding. -/
theorem exists_twoFastPhysical_dangerousPhaseArea
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    {Bmin Bmax Flo Fhi L W wmin D : ℝ}
    (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmin : 0 < Bmin) (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax)
    (hL : 0 ≤ L) (hW : 0 ≤ W) (hwmin : 0 < wmin) (hD : 0 ≤ D)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j)) :
    ∃ ε > 0, ∃ C ≥ 0, ∃ T ≥ 0,
      ∀ (N d E w c : ℝ), 1 ≤ N → T ≤ N^2 → 0 ≤ d → d ≤ min 1 ε*N →
        wmin*N ≤ |w| → |w| ≤ W*N →
        ∃ S : Set (ℝ × ℝ), MeasurableSet S ∧
          volume S ≤ ENNReal.ofReal (C*(N^(-1/3:ℝ)+Real.sqrt (d/N))) ∧
          ∀ (z : ℝ × ℝ), z.1 ∈ Ioc 0 (2*Real.pi) → z.2 ∈ Ioc 0 (2*Real.pi) →
            ∀ m : ℤ, z.1+2*Real.pi*(m:ℝ) ∈ dangerousMomentumInterval D d N E L w →
            ∀ (p : ℝ), 0 ≤ p → E+L < p*(2*Real.pi)^2 →
            ∀ {a a₀ : ℝ} (ha : 0 < a) (_ha₀ : 0 < a₀)
              (hell : RealElliptic (tiltedLayeredField (fun _ => p) B F c) a)
              (_hell₀ : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a₀)
              (hA : BoundedField (tiltedLayeredField (fun _ => p) B F c))
              (hAs : ∀ x i j, tiltedLayeredField (fun _ => p) B F c x i j =
                tiltedLayeredField (fun _ => p) B F c x j i),
              ∀ x ∈ realFibreSpectralShell (tiltedLayeredField (fun _ => p) B F c)
                hA a ha hell hAs (linkedPhase ![z.1,z.2] 0 0) (E-L) (E+L),
                firstChannelL2Projection m x ≠ 0 → z ∈ S := by
  have hBmax : 0 < Bmax := lt_of_lt_of_le hBmin ((hBbounds 0).1.trans (hBbounds 0).2)
  have hFhi : 0 < Fhi := lt_of_lt_of_le hFlo ((hFbounds 0).1.trans (hFbounds 0).2)
  have hB₀ (z : UnitAddCircle) : 0 ≤ B z := hBmin.le.trans (hBbounds z).1
  have hFpos (z : UnitAddCircle) : 0 < F z := hFlo.trans_le (hFbounds z).1
  obtain ⟨K₁,hK₁,hLow⟩ := exists_tiltedPhysicalLowEnergy_measure_bound B F hB hF hBs hFs
    hL hW hBmin hBbounds hFpos hG hGsym hG₀
  obtain ⟨K₂,hK₂,hHigh⟩ := exists_tiltedPhysicalHighEnergy_measure_bound B F hB hF hBs hFs
    hFlo hFbounds hBmax hB₀ (fun z => (hBbounds z).2) hL hG hGsym hG₀
  let A := 1+4*Bmax*W^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨ε,hε,hSmall,hWidth⟩ := exists_twoFastDangerousRatio (A:=A) (L:=L) (B:=Bmax) hD hwmin
  let C₁ := Bmax*D*(Real.sqrt (A+L+1)+ε)*(W+wmin/4)
  let C₂ := 4*K₁*(1+Real.sqrt C₁)/wmin
  let C₃ := 12*K₂*D*Real.sqrt (4*Fhi)
  let C := max C₂ C₃
  let T := max (L+1) (4*Fhi*K₂)
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  refine ⟨ε,hε,C,hC₂.trans (le_max_left _ _),T,?_ ,?_⟩
  · exact (show 0 ≤ L+1 by positivity).trans (le_max_left _ _)
  intro N d E w c hN hTN hd hdMin hwlo hwhi
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hdN : d ≤ N := hdMin.trans (by simpa using mul_le_mul_of_nonneg_right (min_le_left 1 ε) hNpos.le)
  have hdε : d ≤ ε*N := hdMin.trans (mul_le_mul_of_nonneg_right (min_le_right 1 ε) hNpos.le)
  let J := dangerousMomentumInterval D d N E L w
  have hJ : MeasurableSet J := measurableSet_dangerousMomentumInterval D d N E L w
  have hSum : 0 ≤ N^(-1/3:ℝ)+Real.sqrt (d/N) := by positivity
  by_cases hE : E ≤ A*N^2
  · obtain ⟨hR,hSign,hAway,hDrift⟩ := dangerousMomentumInterval_low_geometry hD hd hN hA hL hE
      hdε hε.le hSmall hwmin hwlo hwhi hBmax.le
    have hq₀ : |-w/2| ≤ W*N := by
      rw [abs_div,abs_neg,abs_of_pos (by norm_num : 0 < (2:ℝ))]
      linarith only [abs_nonneg w,hwhi]
    obtain ⟨S,hS,hVol,hCover⟩ := hLow N E (-w/2) (C₁*N*d) (wmin*N/4) c hN hq₀ hR
      (by positivity) J hJ hSign hAway hDrift
    exact ⟨S,hS,hVol.trans (ENNReal.ofReal_le_ofReal
      ((lowPhaseBudget_le hK₁ hC₁ hd hNpos hwmin).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hSum))),hCover⟩
  have hANE : A*N^2 ≤ E := le_of_lt (lt_of_not_ge hE)
  have hNE : N^2 ≤ E := by
    apply le_trans _ hANE
    dsimp only [A]
    nlinarith only [show 0 ≤ 4*Bmax*W^2*N^2 by positivity]
  have hAbove : 4*Bmax*W^2*N^2 ≤ E := by
    apply le_trans _ hANE
    dsimp only [A]
    nlinarith only [sq_nonneg N]
  have hEpos : 0 < E := (sq_pos_of_pos hNpos).trans_le hNE
  have hLE : L+1 ≤ E := (le_max_left _ _).trans (hTN.trans hNE)
  have hKE : 4*Fhi*K₂ ≤ E := (le_max_right _ _).trans (hTN.trans hNE)
  have hRange (q : ℝ) (hq : q ∈ J) : q^2*Bmax ≤ E/2 := by
    have hQuarter := dangerousChannel_highEnergy_quadratic_le_quarter hBmax hD hd hW hNpos
      hL hLE hNE hε.le hdε hAbove hWidth hwhi hq
    linarith only [hQuarter,hEpos]
  obtain ⟨S,hS,hVol,hCover⟩ := hHigh E hEpos hKE J hJ hRange c
  have hEs : 0 < Real.sqrt E := Real.sqrt_pos.mpr hEpos
  have hFs' : 0 < Real.sqrt (4*Fhi) := by positivity
  have hrat : 0 ≤ d/N := div_nonneg hd hNpos.le
  have hrat₁ : d/N ≤ 1 := (div_le_one hNpos).mpr hdN
  have hratRoot : d/N ≤ Real.sqrt (d/N) := by
    have hr₁ : Real.sqrt (d/N) ≤ 1 := by simpa using Real.sqrt_le_sqrt hrat₁
    calc
      _ = Real.sqrt (d/N)*Real.sqrt (d/N) := by rw [← sq,Real.sq_sqrt hrat]
      _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) hr₁
  refine ⟨S,hS,hVol.trans ?_,hCover⟩
  calc
    _ = ENNReal.ofReal (4*K₂*Real.sqrt (4*Fhi)*(dangerousRadius D d N E L / Real.sqrt E)) := by
      rw [volume_dangerousMomentumInterval, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.sqrt_div hEpos.le]
      field_simp [hEs.ne',hFs'.ne']
      ring
    _ ≤ ENNReal.ofReal (C₃*(d/N)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ 4*K₂*Real.sqrt (4*Fhi)*(3*D*d/N) := mul_le_mul_of_nonneg_left
          (dangerousRadius_div_sqrt_le hD hd hNpos hL hLE hNE hdN) (by positivity)
        _ = _ := by dsimp only [C₃]; ring
    _ ≤ ENNReal.ofReal (C*(N^(-1/3:ℝ)+Real.sqrt (d/N))) := by
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left
        (hratRoot.trans (le_add_of_nonneg_left (Real.rpow_nonneg hNpos.le _))) hC₃).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hSum)

end PeriodicAcoustic.Class45
