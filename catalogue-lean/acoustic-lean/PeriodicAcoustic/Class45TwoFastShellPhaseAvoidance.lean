import PeriodicAcoustic.Class45TwoFastPhysicalPhaseArea
import PeriodicAcoustic.Class45TiltedShellHopNorm

/-! One physical transverse phase separates all retained horizontal hops
on the actual mixed spectral shell. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff ENNReal BigOperators

namespace PeriodicAcoustic.Class45

open Class35 Class37 Class38 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1500000 in
/-- One phase works for every retained crossing. On a nonzero physical
source channel, its squared-momentum gap is at least the chosen budget. -/
theorem exists_twoFastPhysical_goodShellPhase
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
      ∀ (N d E c : ℝ), 1 ≤ N → T ≤ N^2 → 0 ≤ d → d ≤ min 1 ε*N →
        ∀ {ι : Type} (I : Finset ι) (w : ι → ℝ),
          (∀ i ∈ I, wmin*N ≤ |w i| ∧ |w i| ≤ W*N) →
          I.card • ENNReal.ofReal (C*(N^(-1/3:ℝ)+Real.sqrt (d/N))) <
            (ENNReal.ofReal (2*Real.pi))^2 →
          ∃ z ∈ Ioc 0 (2*Real.pi) ×ˢ Ioc 0 (2*Real.pi),
            ∀ (p : ℝ), 0 ≤ p → E+L < p*(2*Real.pi)^2 →
            ∀ {a a₀ : ℝ} (ha : 0 < a) (_ha₀ : 0 < a₀)
              (hell : RealElliptic (tiltedLayeredField (fun _ => p) B F c) a)
              (_hell₀ : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a₀)
              (hA : BoundedField (tiltedLayeredField (fun _ => p) B F c))
              (hAs : ∀ x i j, tiltedLayeredField (fun _ => p) B F c x i j =
                tiltedLayeredField (fun _ => p) B F c x j i),
              ∀ i ∈ I, ∀ m : ℤ,
                let q := z.1+2*Real.pi*(m:ℝ)
                let ρ := 2*wmin*D*(d*Real.sqrt (E+L+1)+d^2)
                ρ ≤ |w i*(2*q+w i)| ∨ ∀ x : CellL2,
                  x ∈ realFibreSpectralShell (tiltedLayeredField (fun _ => p) B F c)
                    hA a ha hell hAs (linkedPhase ![z.1,z.2] 0 0) (E-L) (E+L) →
                    physicalFirstChannel m x → x = 0 := by
  classical
  obtain ⟨ε,hε,C,hC,T,hT,hArea⟩ := exists_twoFastPhysical_dangerousPhaseArea B F hB hF hBs hFs
    hFlo hFbounds hBmin hBbounds hL hW hwmin hD hG hGsym hG₀
  refine ⟨ε,hε,C,hC,T,hT,?_⟩
  intro N d E c hN hTN hd hdMin ι I w hw hBudget
  have hEach (i : ι) (hi : i ∈ I) := hArea N d E (w i) c hN hTN hd hdMin (hw i hi).1 (hw i hi).2
  choose S _hMeas hVol hCover using hEach
  let V (i : ι) := if hi : i ∈ I then S i hi else ∅
  let Box := Ioc (0:ℝ) (2*Real.pi) ×ˢ Ioc (0:ℝ) (2*Real.pi)
  have hBox : volume Box = (ENNReal.ofReal (2*Real.pi))^2 := by
    dsimp only [Box]
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc,sub_zero,pow_two]
  have hUnion : volume (⋃ i ∈ I, V i) < volume Box := by
    rw [hBox]
    refine ((measure_biUnion_finset_le I V).trans ?_).trans_lt hBudget
    rw [← Finset.sum_const]
    exact Finset.sum_le_sum (fun i hi => by simpa only [V,dite_eq_left hi] using hVol i hi)
  obtain ⟨z,hz,hzAvoid⟩ := not_subset.mp (fun h => hUnion.not_ge (measure_mono h))
  refine ⟨z,hz,?_⟩
  intro p hp hPad a a₀ ha ha₀ hell hell₀ hA hAs i hi m
  dsimp only
  let q := z.1+2*Real.pi*(m:ℝ)
  let R := dangerousRadius D d N E L
  by_cases hq : q ∈ dangerousMomentumInterval D d N E L (w i)
  · right
    intro x hx hxch
    by_contra hxne
    have hproj : firstChannelL2Projection m x ≠ 0 := by
      rw [(firstChannelL2Projection_eq_self_iff m x).mpr hxch]
      exact hxne
    have hzS := hCover i hi z hz.1 hz.2 m hq p hp hPad ha ha₀ hell hell₀ hA hAs x hx hproj
    exact hzAvoid (mem_iUnion₂.mpr ⟨i,hi,by simpa only [V,dite_eq_left hi] using hzS⟩)
  · left
    have hNpos : 0 < N := zero_lt_one.trans_le hN
    have hR : 0 ≤ R := by dsimp only [R,dangerousRadius]; positivity
    have hDist : R ≤ |q+w i/2| := le_of_lt (lt_of_not_ge hq)
    change 2*wmin*D*(d*Real.sqrt (E+L+1)+d^2) ≤ |w i*(2*q+w i)|
    calc
      _ = (2*(wmin*N))*R := by dsimp only [R,dangerousRadius]; field_simp [hNpos.ne']
      _ ≤ (2*|w i|)*|q+w i/2| := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hw i hi).1 (by norm_num)) hDist hR (by positivity)
      _ = _ := by
        rw [abs_mul,show 2*q+w i = 2*(q+w i/2) by ring,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ))]
        ring

end PeriodicAcoustic.Class45
