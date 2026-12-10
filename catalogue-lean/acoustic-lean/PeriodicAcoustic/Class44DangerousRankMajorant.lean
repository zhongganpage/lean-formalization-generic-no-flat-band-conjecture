import PeriodicAcoustic.Class44HighEnergyRankDangerous
import PeriodicAcoustic.Class41PhysicalHighEnergyMeasure
import PeriodicAcoustic.Class41DangerousChannelRange

/-! The high-energy dangerous interval admits an explicit measurable
rank majorant. Its phase integral retains every spectral multiplicity. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff ENNReal

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The folded free rank count, restricted before folding to an
unfolded momentum set. -/
def foldedFreeRankOn (level : ℝ → ℝ) (p K : ℝ) (J : Set ℝ) (m : ℤ) (b : ℝ × ℝ) : ℝ≥0∞ :=
  (Prod.fst ⁻¹' J).indicator (fun z : ℝ × ℝ => ∑' n : ℤ,
    (squaredBand (level z.1) K).indicator (fun _ => (1 : ℝ≥0∞))
      (z.2+p*(n : ℝ))) (b.1+p*(m : ℝ),b.2)

/-- Each member of the folded family is measurable on the phase box. -/
theorem measurable_foldedFreeRankOn (level : ℝ → ℝ) (hlevel : Measurable level) (p K : ℝ)
    {J : Set ℝ} (hJ : MeasurableSet J) (m : ℤ) : Measurable (foldedFreeRankOn level p K J m) := by
  let f (z : ℝ × ℝ) := ∑' n : ℤ, (squaredBand (level z.1) K).indicator (fun _ => (1 : ℝ≥0∞))
    (z.2+p*(n : ℝ))
  let g (z : ℝ × ℝ) := (z.1+p*(m : ℝ),z.2)
  have hf : Measurable f := measurable_foldedSquaredBandCount level hlevel p K
  have hg : Measurable g := (measurable_fst.add measurable_const).prodMk measurable_snd
  exact (hf.indicator (hJ.preimage measurable_fst)).comp hg

/-- Unfolding this measurable majorant and integrating its last-phase
sections gives the high-energy expected rank bound. -/
theorem lintegral_foldedFreeRankOn_layered_le (F B : ℝ → ℝ) {Bmax Flo Fhi p K E : ℝ}
    (hF : Continuous F) (hB : Continuous B) (hFlo : 0 < Flo)
    (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hp : 0 < p)
    (hK : 0 ≤ K) (hE : 0 < E) (hLarge : 4*Fhi*K ≤ E)
    {J : Set ℝ} (hJ : MeasurableSet J) (hBarrier : ∀ q ∈ J, q^2*Bmax ≤ E/2) :
    let level (q : ℝ) := E*opticalLength F (layeredEnergyWeight B (q^2/E))^2
    (∫⁻ b : ℝ × ℝ, ∑' m : ℤ, foldedFreeRankOn level p K J m b
      ∂((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)))) ≤
      ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi)))*volume J := by
  dsimp only
  let level (q : ℝ) := E*opticalLength F (layeredEnergyWeight B (q^2/E))^2
  let f (z : ℝ × ℝ) := ∑' n : ℤ, (squaredBand (level z.1) K).indicator (fun _ => (1 : ℝ≥0∞))
    (z.2+p*(n : ℝ))
  let g := (Prod.fst ⁻¹' J).indicator f
  have hLevel : Measurable level := (continuous_layeredEnergyOpticalLevel F B E hF hB
    (fun z => (hFlo.trans_le (hFbounds z).1).ne')).measurable
  have hg : Measurable g := (measurable_foldedSquaredBandCount level hLevel p K).indicator
    (hJ.preimage measurable_fst)
  change (∫⁻ b : ℝ × ℝ, ∑' m : ℤ, g (b.1+p*(m : ℝ),b.2)
    ∂((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)))) ≤ _
  rw [lintegral_foldedChannelSum_prod_eq hp g hg]
  let M := ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi)))
  refine (lintegral_mono (g := J.indicator (fun _ => M)) ?_).trans_eq (lintegral_indicator_const hJ M)
  intro q
  by_cases hq : q ∈ J
  · rw [indicator_of_mem hq]
    have he (b : ℝ) : g (q,b) = f (q,b) :=
      indicator_of_mem (show (q,b) ∈ Prod.fst ⁻¹' J from hq) f
    simp_rw [he]
    exact lintegral_layeredEnergy_freeBandCount_le F B hF hB hFlo hFbounds hB0 hBmax hp hK hE
      (hBarrier q hq) hLarge
  · rw [indicator_of_notMem hq]
    have he (b : ℝ) : g (q,b) = 0 := indicator_of_notMem (show (q,b) ∉ Prod.fst ⁻¹' J from hq) f
    simp_rw [he,lintegral_zero]
    exact le_rfl

private theorem widening_cutoff {B H : ℝ}
    (hH : max 1 ((8*Real.sqrt B)^2) ≤ H) : 8*H^(1/5:ℝ)*Real.sqrt B ≤ H := by
  have hH₁ : 1 ≤ H := (le_max_left _ _).trans hH
  have hExp : H^(1/5:ℝ) ≤ Real.sqrt H := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hH₁ (by norm_num)
  have hScale : 8*Real.sqrt B ≤ Real.sqrt H := by
    rw [← Real.sqrt_sq (show 0 ≤ 8*Real.sqrt B by positivity)]
    exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hH)
  calc
    _ = (8*Real.sqrt B)*H^(1/5:ℝ) := by ring
    _ ≤ Real.sqrt H*Real.sqrt H :=
      mul_le_mul hScale hExp (Real.rpow_nonneg (zero_le_one.trans hH₁) _) (Real.sqrt_nonneg _)
    _ = H := Real.mul_self_sqrt (zero_le_one.trans hH₁)

set_option maxHeartbeats 1000000 in
/-- At the source widening `D = |h|^(1/5)`, a high-energy physical
dangerous rank has a jointly measurable majorant with phase integral
`O(D / |h|)`. Both constants and the required cutoff are uniform in
the energy and axial padding. -/
theorem exists_highEnergy_dangerousRankMajorant
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmax Flo Fhi L : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hL : 0 ≤ L)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j)) :
    ∃ A C H₀ : ℝ, 0 < A ∧ 0 ≤ C ∧ 1 ≤ H₀ ∧ ∀ h : ℤ,
      let H := |(h : ℝ)|
      let D := H^(1/5:ℝ)
      let p := 2*Real.pi
      let w := p*(h : ℝ)
      H₀ ≤ H → ∀ E : ℝ, A*H^2 ≤ E →
      let J := {q : ℝ | |q+w/2| ≤ D*Real.sqrt (E+L+1)/H}
      let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p))
      ∃ R : ℤ → ℝ × ℝ → ℝ≥0∞,
        (∀ m, Measurable (R m)) ∧
        (∫⁻ b : ℝ × ℝ, ∑' m : ℤ, R m b ∂μ) ≤ ENNReal.ofReal (C*D/H) ∧
        ∀ (d : ℝ), 0 ≤ d → ∀ (a : ℝ) (ha : 0 < a)
          (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a),
          E+L < d*p^2 →
          let T := stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0
          let hT := continuous_boundedField (stationaryField_continuous (fun _ => d)
            (layeredTransverseMatrix B 0 F) 0 continuous_const hG)
          let hs := stationaryField_symmetric (fun _ => d) (layeredTransverseMatrix B 0 F) 0 hGsym
          ∀ (m : ℤ) (b : ℝ × ℝ), b.1+p*(m : ℝ) ∈ J →
            (Module.finrank ℂ (physicalChannelShell T hT a ha hell hs
              (linkedPhase ![b.1,b.2] 0 0) (E-L) (E+L) m) : ℝ≥0∞) ≤ R m b := by
  obtain ⟨K,hK,hBand⟩ := exists_layeredEnergy_physicalRank_le_freeBand F B hF hB hFs hBs
    hFlo hFbounds hBmaxPos hB0 hBmax hL hG hGsym hG₀
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp only [p]; positivity
  have hFhi : 0 < Fhi := hFlo.trans_le ((hFbounds 0).1.trans (hFbounds 0).2)
  let A := 1+(L+1)+4*Fhi*K+4*Bmax*p^2
  let C := 16*K*Real.sqrt Fhi
  let H₀ := max 1 ((8*Real.sqrt Bmax)^2)
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A,C,H₀,hA,by dsimp only [C]; positivity,le_max_left _ _,?_⟩
  intro h
  dsimp only
  intro hH E hE
  let H := |(h : ℝ)|
  let D := H^(1/5:ℝ)
  let w := p*(h : ℝ)
  let J := {q : ℝ | |q+w/2| ≤ D*Real.sqrt (E+L+1)/H}
  let F' (z : ℝ) := F (z : UnitAddCircle)
  let B' (z : ℝ) := B (z : UnitAddCircle)
  let level (q : ℝ) := E*opticalLength F' (layeredEnergyWeight B' (q^2/E))^2
  have hH₁ : 1 ≤ H := (le_max_left _ _).trans hH
  have hHpos : 0 < H := zero_lt_one.trans_le hH₁
  have hHsq : 1 ≤ H^2 := by nlinarith only [hH₁,sq_nonneg (H-1)]
  have hAE : A ≤ E := (le_mul_of_one_le_right hA.le hHsq).trans hE
  have hEpos : 0 < E := hA.trans_le hAE
  have hFK : 0 ≤ 4*Fhi*K := by positivity
  have hBW : 0 ≤ 4*Bmax*p^2 := by positivity
  have hEL : L+1 ≤ E := by dsimp only [A] at hAE; linarith only [hAE,hFK,hBW]
  have hLarge : 4*Fhi*K ≤ E := by dsimp only [A] at hAE; linarith only [hAE,hL,hBW]
  have hGrowth : 4*Bmax*p^2*H^2 ≤ E := by
    refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg H)).trans hE
    dsimp only [A]
    linarith only [hFK,hL]
  have hJ : MeasurableSet J :=
    (isClosed_le (continuous_id.add continuous_const).abs continuous_const).measurableSet
  have hWind : |w| ≤ p*H := by
    dsimp only [w,H]
    rw [abs_mul,abs_of_pos hp]
  have hD : 0 ≤ D := Real.rpow_nonneg hHpos.le _
  have hBarrier (q : ℝ) (hq : q ∈ J) : q^2*Bmax ≤ E/2 := by
    have he := dangerousChannel_quadratic_le_quarter hBmaxPos hD hp.le hHpos hL hEL hGrowth
      (widening_cutoff hH) hWind hq
    linarith only [he,hEpos]
  have hLevel : Measurable level := (continuous_layeredEnergyOpticalLevel F' B' E hFs.continuous
    hBs.continuous (fun z => (hFlo.trans_le (hFbounds z).1).ne')).measurable
  refine ⟨foldedFreeRankOn level p K J,measurable_foldedFreeRankOn level hLevel p K hJ,?_,?_⟩
  · refine (lintegral_foldedFreeRankOn_layered_le F' B' hFs.continuous hBs.continuous hFlo
      (fun z => hFbounds _) (fun z => hB0 _) (fun z => hBmax _) hp hK.le hEpos hLarge hJ hBarrier).trans ?_
    have hCeq : 16*K*D*Real.sqrt Fhi/H = C*D/H := by
      dsimp only [C]
      ring
    exact (opticalWidth_mul_dangerousInterval_le (w := w) hEpos hFhi hK.le hD hHpos hEL).trans_eq
      (congrArg ENNReal.ofReal hCeq)
  · intro d hd a ha hell hhi m b hb
    obtain ⟨S,hRank,hS⟩ := hBand E hEpos ![b.1,b.2] m (hBarrier _ hb) d hd a ha hell hhi
    rw [foldedFreeRankOn,indicator_of_mem (show (b.1+p*(m : ℝ),b.2) ∈ Prod.fst ⁻¹' J from hb)]
    exact natCast_le_foldedFreeBandCount_of_finset S hRank hS

end PeriodicAcoustic.Class44
