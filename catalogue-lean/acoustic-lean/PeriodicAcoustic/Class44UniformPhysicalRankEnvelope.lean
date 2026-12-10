import PeriodicAcoustic.Class44PhysicalRankMajorant
import PeriodicAcoustic.Class44DangerousRankMajorant
import PeriodicAcoustic.Class44LowEnergyRankEnvelope
import PeriodicAcoustic.Class44RankEnvelopeJoin

/-! One measurable rank majorant with uniform total mass and the
two small-denominator rates at the same physical phase box. -/

noncomputable section

open MeasureTheory Set UnitAddTorus Module
open scoped ContDiff ENNReal

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1500000 in
/-- A single measurable envelope dominates the physical ranks and
controls both the full and the small-denominator phase integrals.
The envelope is uniform over every admissible axial padding. -/
theorem exists_uniform_layeredPhysicalRank_envelope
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
    let T (d : ℝ) := stationaryField (fun _ => d) G 0
    let hT (d : ℝ) := continuous_boundedField (stationaryField_continuous
      (fun _ => d) G 0 continuous_const hG)
    let hs (d : ℝ) := stationaryField_symmetric (fun _ => d) G 0 hGsym
    let Rank (E : ℝ) (b : ℝ × ℝ) (m : ℤ) (d a : ℝ) (ha : 0 < a)
        (hell : RealElliptic (T d) a) :=
      finrank ℂ (physicalChannelShell (T d) (hT d) a ha hell (hs d)
        (linkedPhase ![b.1,b.2] 0 0) (E-L) (E+L) m)
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p))
    ∃ (A C Klo Khi H₀ : ℝ), 0 < A ∧ 0 ≤ C ∧ 0 ≤ Klo ∧ 0 ≤ Khi ∧ 1 ≤ H₀ ∧
      ∀ h : ℤ, let H := |(h : ℝ)|
      H₀ ≤ H → ∀ E ≥ 0,
        let w := p*(h : ℝ)
        let J := {q : ℝ | |q+w/2| ≤ H^(1/5:ℝ)*Real.sqrt (E+L+1)/H}
        let D (m : ℤ) := {z : ℝ × ℝ | z.1+p*(m:ℝ) ∈ J}
        ∃ M : ℤ → ℝ × ℝ → ℝ≥0∞,
          (∀ m, Measurable (M m)) ∧
          (∀ (d a : ℝ), 0 ≤ d → ∀ (ha : 0 < a) (hell : RealElliptic (T d) a),
            E+L < d*p^2 → ∀ (m : ℤ) (b : ℝ × ℝ), b.2 ∈ Ioc 0 p →
              (Rank E b m d a ha hell : ℝ≥0∞) ≤ M m b) ∧
          (∫⁻ b : ℝ × ℝ, ∑' m : ℤ, M m b ∂μ) ≤ ENNReal.ofReal C ∧
          (∫⁻ b : ℝ × ℝ, ∑' m : ℤ, (D m).indicator (M m) b ∂μ) ≤
            ENNReal.ofReal (if E ≤ A*H^2 then Klo*H^(-(1/3:ℝ)) else Khi*H^(-(4/5:ℝ))) := by
  classical
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp only [p]; positivity
  let G := layeredTransverseMatrix B 0 F
  let T (d : ℝ) := stationaryField (fun _ => d) G 0
  let hT (d : ℝ) := continuous_boundedField (stationaryField_continuous
    (fun _ => d) G 0 continuous_const hG)
  let hs (d : ℝ) := stationaryField_symmetric (fun _ => d) G 0 hGsym
  let Rank (E : ℝ) (b : ℝ × ℝ) (m : ℤ) (d a : ℝ) (ha : 0 < a)
      (hell : RealElliptic (T d) a) :=
    finrank ℂ (physicalChannelShell (T d) (hT d) a ha hell (hs d)
      (linkedPhase ![b.1,b.2] 0 0) (E-L) (E+L) m)
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p))
  obtain ⟨R,C,hC,hRm,hRp,hRi⟩ := exists_uniform_layeredPhysicalRank_majorant F B hF hB hFs hBs
    hFlo hFbounds hBmin hBbounds hL hG hGsym hG₀
  have hBpos : 0 < Bmax := hBmin.trans_le ((hBbounds 0).1.trans (hBbounds 0).2)
  obtain ⟨A,Khi,Hhi,hA,hKhi,hHhi,hHigh⟩ := exists_highEnergy_dangerousRankMajorant F B hF hB hFs hBs
    hFlo hFbounds hBpos (fun z => hBmin.le.trans (hBbounds z).1) (fun z => (hBbounds z).2)
    hL hG hGsym hG₀
  obtain ⟨Klo,hKlo,N₀,hN₀,hLow⟩ := exists_lowEnergy_paddedChannelShell_rankEnvelope
    B F hB hF hBs hFs (fun z => hFlo.trans_le (hFbounds z).1) hG hGsym hG₀
    (D := 1) hA.le hL zero_le_one hp hp.le hBmin hBpos.le
    (fun z => (hBbounds z).1) (fun z => (hBbounds z).2)
  let H₀ := max Hhi (N₀:ℝ)
  have hH₀ : 1 ≤ H₀ := hHhi.trans (le_max_left _ _)
  refine ⟨A,C,Klo,Khi,H₀,hA,hC,hKlo,hKhi,hH₀,?_⟩
  intro h
  dsimp only
  intro hh E hE
  let H := |(h : ℝ)|
  let w := p*(h : ℝ)
  let J := {q : ℝ | |q+w/2| ≤ H^(1/5:ℝ)*Real.sqrt (E+L+1)/H}
  let D (m : ℤ) := {z : ℝ × ℝ | z.1+p*(m:ℝ) ∈ J}
  have hH : 0 < H := zero_lt_one.trans_le (hH₀.trans hh)
  have hJ : MeasurableSet J :=
    (isClosed_le (continuous_id.add continuous_const).abs continuous_const).measurableSet
  have hD (m : ℤ) : MeasurableSet (D m) := hJ.preimage (measurable_fst.add measurable_const)
  let Fold (m : ℤ) (z : ℝ × ℝ) := R E (z.1+p*(m:ℝ),z.2)
  have hFold (m : ℤ) : Measurable (Fold m) :=
    (hRm E).comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
  let S₀ (m : ℤ) (z : ℝ × ℝ) : Set ℝ≥0∞ :=
    {v | z.2 ∈ Ioc 0 p ∧ ∃ (d a : ℝ) (_hd : 0 ≤ d) (ha : 0 < a)
      (hell : RealElliptic (T d) a), E+L < d*p^2 ∧ v = (Rank E z m d a ha hell : ℝ≥0∞)}
  let rank (m : ℤ) (z : ℝ × ℝ) := sSup (S₀ m z)
  have hRankFold (m : ℤ) (z : ℝ × ℝ) : rank m z ≤ Fold m z := by
    apply sSup_le
    rintro _ ⟨hz,d,a,hd,ha,hell,hPad,rfl⟩
    have hzt : (![z.1,z.2] : TransversePhase) 1 ∈ Ioc 0 p := hz
    have he := hRp E hE ![z.1,z.2] hzt m d hd a ha hell hPad
    simpa only [Fold,Rank,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] using he
  let rate := if E ≤ A*H^2 then Klo*H^(-(1/3:ℝ)) else Khi*H^(-(4/5:ℝ))
  have hRestricted : ∃ M : ℤ → ℝ × ℝ → ℝ≥0∞,
      (∀ m, Measurable (M m)) ∧ (∀ m z, z ∈ D m → rank m z ≤ M m z) ∧
      (∫⁻ z : ℝ × ℝ, ∑' m : ℤ, (D m).indicator (M m) z ∂μ) ≤ ENNReal.ofReal rate := by
    by_cases hEL : E ≤ A*H^2
    · have hhN : (h.natAbs:ℝ) = H := by simp only [H,Nat.cast_natAbs,Int.cast_abs]
      have hN : N₀ ≤ h.natAbs := by
        have hNe : (N₀:ℝ) ≤ (h.natAbs:ℝ) := (le_max_right Hhi (N₀:ℝ)).trans (hh.trans_eq hhN.symm)
        exact_mod_cast hNe
      have hELN : E ≤ A*(h.natAbs:ℝ)^2 := by rw [hhN]; exact hEL
      have hw : |w| = p*(h.natAbs:ℝ) := by rw [hhN]; dsimp only [w,H]; rw [abs_mul,abs_of_pos hp]
      obtain ⟨M,hM,hPt,hAvg⟩ := hLow h.natAbs hN E w hELN hw.ge hw.le
      refine ⟨M,hM,?_,?_⟩
      · intro m z _
        apply sSup_le
        rintro _ ⟨_,d,a,hd,ha,hell,hPad,rfl⟩
        exact hPt d a hd ha hell hPad z m
      · have hrpow : H^(2/3:ℝ)/H = H^(-(1/3:ℝ)) := by
          rw [← Real.rpow_sub_one hH.ne']
          norm_num
        simpa only [p,μ,D,J,hhN,one_mul,mul_div_assoc,hrpow,rate,hEL,ite_true] using hAvg
    · have hHi : Hhi ≤ H := (le_max_left _ _).trans hh
      obtain ⟨M,hM,hAvg,hPt⟩ := hHigh h hHi E (le_of_lt (lt_of_not_ge hEL))
      refine ⟨M,hM,?_,?_⟩
      · intro m z hz
        apply sSup_le
        rintro _ ⟨_,d,a,hd,ha,hell,hPad,rfl⟩
        exact hPt d hd a ha hell hPad m z hz
      · have hPow : H^(1/5:ℝ)/H = H^(-(4/5:ℝ)) := by
          rw [← Real.rpow_sub_one hH.ne']
          norm_num
        have hBound : (∫⁻ z : ℝ × ℝ, ∑' m : ℤ, (D m).indicator (M m) z ∂μ) ≤
            ∫⁻ z : ℝ × ℝ, ∑' m : ℤ, M m z ∂μ := by
          refine lintegral_mono (fun z => ENNReal.tsum_le_tsum (fun m => ?_))
          by_cases hz : z ∈ D m
          · rw [indicator_of_mem hz]
          · rw [indicator_of_notMem hz]
            exact zero_le
        refine hBound.trans ?_
        have hAvg' : (∫⁻ z : ℝ × ℝ, ∑' m : ℤ, M m z ∂μ) ≤
            ENNReal.ofReal (Khi*H^(1/5:ℝ)/H) := hAvg
        rw [mul_div_assoc,hPow] at hAvg'
        simpa only [rate,ite_eq_right hEL] using hAvg'
  obtain ⟨M,hM,hRank,hPart⟩ := hRestricted
  obtain ⟨M',hM',hRank',hTot',hPart'⟩ :=
    exists_measurable_rankEnvelope_of_two_bounds μ D hD rank Fold M hFold hM hRankFold hRank
  refine ⟨M',hM',?_,hTot'.trans (hRi E hE),hPart'.trans hPart⟩
  intro d a hd ha hell hPad m z hz
  have hmem : (Rank E z m d a ha hell : ℝ≥0∞) ∈ S₀ m z :=
    ⟨hz,d,a,hd,ha,hell,hPad,rfl⟩
  exact (le_sSup hmem).trans (hRank' m z)

end PeriodicAcoustic.Class44
