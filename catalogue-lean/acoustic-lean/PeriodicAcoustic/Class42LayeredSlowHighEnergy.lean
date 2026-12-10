import PeriodicAcoustic.Class42LayeredSlowShift

/-! One phase set controls all bounded nonzero slow shifts above a
common energy threshold. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff ENNReal

namespace PeriodicAcoustic.Class42

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1500000 in
/-- At high energy there is a measurable exceptional phase set of
arbitrarily small area such that every prescribed bounded nonzero
slow hop has arbitrarily small physical shell compression. -/
theorem exists_layeredSlowShift_badPhase_of_highEnergy
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmax Flo Fhi L : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hL : 0 ≤ L)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {Q δ η : ℝ} (hQ : 0 ≤ Q) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ E₀ ≥ 1, ∀ E ≥ E₀,
      let p := 2*Real.pi
      let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p))
      ∃ bad : Set (ℝ × ℝ), MeasurableSet bad ∧ μ bad ≤ ENNReal.ofReal η ∧
        ∀ b ∉ bad, ∀ d ≥ 0, ∀ (a : ℝ) (ha : 0 < a)
          (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a),
          E+L < d*p^2 →
          let G := layeredTransverseMatrix B 0 F
          let A := stationaryField (fun _ => d) G 0
          let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
          let hs := stationaryField_symmetric (fun _ => d) G 0 hGsym
          let P := realFibreSpectralShellProjection A hA a ha hell hs (linkedPhase ![b.1,b.2] 0 0)
            (E-L) (E+L)
          let M := fieldEntryCLM A hA 1 1
          ∀ n : ℤ, n ≠ 0 → |(n:ℝ)| ≤ Q →
            ‖P.comp (M.comp ((characterL2Mul (firstChannelCharacter n)).comp P))‖ ≤ δ := by
  obtain ⟨K,hK,hBad⟩ := exists_layeredBoundedChannel_badPhase F B hF hB hFs hBs
    hFlo hFbounds hBmaxPos hB0 hBmax hL hG hGsym hG₀
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp only [p]; positivity
  have hFhi : 0 < Fhi := hFlo.trans_le ((hFbounds 0).1.trans (hFbounds 0).2)
  let R := p*(Q+1)+2*L/(p*δ)
  have hR : 0 < R := by dsimp only [R]; positivity
  let T := 4*Fhi*(4*K*R/η)^2
  let E₀ := max 1 (max (4*Fhi*K) (max (2*R^2*Bmax) T))
  refine ⟨E₀,le_max_left _ _,?_⟩
  intro E hE
  have hTerms : 1 ≤ E ∧ 4*Fhi*K ≤ E ∧ 2*R^2*Bmax ≤ E ∧ T ≤ E := by
    simpa only [E₀,max_le_iff] using hE
  have hEpos : 0 < E := zero_lt_one.trans_le hTerms.1
  have hBarrier : R^2*Bmax ≤ E/2 := by linarith only [hTerms.2.2.1]
  obtain ⟨bad,hbad,hArea,hEmpty⟩ := hBad E hEpos hTerms.2.1 R hR.le hBarrier
  have hSqrt : 4*K*R/η ≤ Real.sqrt (E/(4*Fhi)) := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (by positivity : 0 < 4*Fhi)).mpr
    simpa only [T,mul_comm] using hTerms.2.2.2
  have hBound : ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi))) * ENNReal.ofReal (2*R) ≤
      ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
    have h := (div_le_iff₀ hη).mp hSqrt
    linarith only [h]
  intro p' μ
  refine ⟨bad,hbad,hArea.trans hBound,?_⟩
  intro b hb d hd a ha hell hPad G A hA hs P M n hn hN
  let w := p*(n:ℝ)
  have hw : |w| = p*|(n:ℝ)| := by rw [abs_mul,abs_of_pos hp]
  have hwR : |w| ≤ R := by
    rw [hw]
    calc
      p*|(n:ℝ)| ≤ p*Q := mul_le_mul_of_nonneg_left hN hp.le
      _ ≤ p*(Q+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hp.le
      _ ≤ R := le_add_of_nonneg_right (by positivity)
  have hN₁ : (1:ℝ) ≤ |(n:ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |n| from by have := abs_pos.mpr hn; omega)
  have hwp : p ≤ |w| := by
    rw [hw]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hN₁ hp.le
  have hSmall : 2*L/(|w| * R) ≤ δ := by
    apply (div_le_iff₀ (mul_pos (hp.trans_le hwp) hR)).mpr
    calc
      2*L ≤ R*(p*δ) := (div_le_iff₀ (mul_pos hp hδ)).mp (by
        dsimp only [R]
        exact le_add_of_nonneg_left (by positivity))
      _ ≤ R*(|w| * δ) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hwp hδ.le) hR.le
      _ = δ*(|w| * R) := by ring
  have hShift := layeredSlowShellShift_opNorm_le_of_channelEmpty B F d a ha hG hGsym
    hell ![b.1,b.2] n hn E hL hwR (fun m hm => hEmpty b hb m hm d hd a ha hell hPad)
  exact hShift.trans hSmall

end PeriodicAcoustic.Class42
