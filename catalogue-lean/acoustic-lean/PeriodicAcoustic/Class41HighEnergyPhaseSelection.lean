import PeriodicAcoustic.Class41PhysicalHighEnergyMeasure
import PeriodicAcoustic.Class41DangerousChannelRange

/-! One high-energy transverse phase clears every retained dangerous
momentum window. The cutoff is uniform in energy and the shell padding. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff ENNReal

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- All dangerous channels for a finite family of windings can be
cleared by the same good phase at each sufficiently high energy.
Only the upper linear bound on the winding is needed in this regime. -/
theorem exists_layeredHighEnergy_common_goodPhase {ι : Type*} [Fintype ι]
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    {Bmax Flo Fhi L D W : ℝ}
    (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    (wind : ι → ℕ → ℤ) (Nseed : ℕ)
    (hwind : ∀ i N, Nseed ≤ N → |2*Real.pi*(wind i N:ℝ)| ≤ W*N) :
    ∃ A > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ E : ℝ, A*(N:ℝ)^2 ≤ E →
      ∃ b : TransversePhase, (∀ j, b j ∈ Ioo 0 (2*Real.pi)) ∧
        ∀ i : ι, ∀ m : ℤ,
          |b 0+2*Real.pi*(m:ℝ)+(2*Real.pi*(wind i N:ℝ))/2| ≤ D*Real.sqrt (E+L+1)/N →
          ∀ (d : ℝ) (_hd : 0 ≤ d) (a₀ : ℝ) (ha₀ : 0 < a₀)
            (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a₀),
            E+L < d*(2*Real.pi)^2 →
              (firstChannelL2Projection m).comp
                (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
                  hG hGsym d ha₀ hell b 0 E L 0).starProjection = 0 := by
  classical
  obtain ⟨K,hK,hMeasure⟩ := exists_layeredPhysicalHighEnergy_measure_bound B F hB hF hBs hFs
    hFlo hFbounds hBmaxPos hB0 hBmax hL hG hGsym hG₀
  let p := 2*Real.pi
  let C := 16*K*D*Real.sqrt Fhi
  let A := 1+(L+1)+4*Fhi*K+4*Bmax*W^2
  have hp : 0 < p := by dsimp only [p]; positivity
  have hFhi : 0 < Fhi := hFlo.trans_le ((hFbounds 0).1.trans (hFbounds 0).2)
  have hA₁ : L+1 ≤ A := by
    dsimp only [A]
    have hFK : 0 ≤ 4*Fhi*K := by positivity
    have hBW : 0 ≤ 4*Bmax*W^2 := by positivity
    linarith
  have hA₂ : 4*Fhi*K ≤ A := by
    dsimp only [A]
    have hBW : 0 ≤ 4*Bmax*W^2 := by positivity
    linarith
  have hA₃ : 4*Bmax*W^2 ≤ A := by
    dsimp only [A]
    have hFK : 0 ≤ 4*Fhi*K := by positivity
    linarith
  have hA : 0 < A := (by linarith : 0 < L+1).trans_le hA₁
  let R := max (1:ℝ) (max (Nseed:ℝ)
    (max (8*D*Real.sqrt Bmax) ((Fintype.card ι:ℝ)*C/p^2)))
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt R
  refine ⟨A,hA,N₀,?_⟩
  intro N hN E hE
  have hRN : R < (N:ℝ) := hN₀.trans_le (by exact_mod_cast hN)
  have hN₁ : 1 ≤ (N:ℝ) := (le_max_left _ _).trans hRN.le
  have hNpos : 0 < (N:ℝ) := zero_lt_one.trans_le hN₁
  have hNseed : Nseed ≤ N := by exact_mod_cast
    ((le_max_left _ _).trans ((le_max_right _ _).trans hRN.le) : (Nseed:ℝ) ≤ (N:ℝ))
  have hDN : 8*D*Real.sqrt Bmax ≤ (N:ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRN.le))
  have hRatio : (Fintype.card ι:ℝ)*C/p^2 < (N:ℝ) :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hRN))
  have hN₂ : 1 ≤ (N:ℝ)^2 := by
    rw [pow_two]
    exact hN₁.trans (le_mul_of_one_le_right hNpos.le hN₁)
  have hAE : A ≤ E := (le_mul_of_one_le_right hA.le hN₂).trans hE
  have hEpos := hA.trans_le hAE
  have hEL : L+1 ≤ E := hA₁.trans hAE
  have hLarge : 4*Fhi*K ≤ E := hA₂.trans hAE
  have hEgrowth : 4*Bmax*W^2*(N : ℝ)^2 ≤ E :=
    (mul_le_mul_of_nonneg_right hA₃ (sq_nonneg _)).trans hE
  let w (i : ι) : ℝ := 2*Real.pi*(wind i N:ℝ)
  let J (i : ι) : Set ℝ := {q | |q+w i/2| ≤ D*Real.sqrt (E+L+1)/N}
  let S (i : ι) : Set (ℝ × ℝ) := {z |
    z.1 ∈ Ioc 0 p ∧ z.2 ∈ Ioc 0 p ∧
      ∃ m : ℤ, z.1+p*(m:ℝ) ∈ J i ∧
        ∃ (d : ℝ) (_hd : 0 ≤ d) (a₀ : ℝ) (ha₀ : 0 < a₀)
          (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a₀),
          E+L < d*p^2 ∧ ∃ x ∈ paddedTransverseRowShell
            (layeredTransverseMatrix B 0 F) hG hGsym d ha₀ hell ![z.1,z.2] 0 E L 0,
              firstChannelL2Projection m x ≠ 0}
  have hJ (i : ι) : MeasurableSet (J i) :=
    (isClosed_le (continuous_id.add continuous_const).abs continuous_const).measurableSet
  have hRange (i : ι) (q : ℝ) (hq : q ∈ J i) : q^2*Bmax ≤ E/2 := by
    have h := dangerousChannel_quadratic_le_quarter hBmaxPos hD hW hNpos hL hEL hEgrowth hDN
      (hwind i N hNseed) hq
    linarith
  have hEach (i : ι) : volume (S i) ≤ ENNReal.ofReal (C/N) :=
    (hMeasure E hEpos hLarge (J i) (hJ i) (hRange i) (S i) (fun _ hz => hz)).trans
      (opticalWidth_mul_dangerousInterval_le hEpos hFhi hK.le hD hNpos hEL)
  let Q : Set (ℝ × ℝ) := Ioo 0 p ×ˢ Ioo 0 p
  have hVol : volume Q = ENNReal.ofReal (p^2) := by
    change (volume : Measure (ℝ × ℝ)) (Ioo 0 p ×ˢ Ioo 0 p) = _
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,sub_zero,pow_two,
      ENNReal.ofReal_mul hp.le]
  have hSmall : volume (⋃ i, S i) < volume Q := by
    have hStrict : (Fintype.card ι:ℝ)*(C/N) < p^2 := by
      rw [← mul_div_assoc]
      have hR := (div_lt_iff₀ (sq_pos_of_pos hp)).mp hRatio
      exact (div_lt_iff₀ hNpos).mpr (by simpa only [mul_comm] using hR)
    calc
      _ ≤ ∑' i, volume (S i) := measure_iUnion_le _
      _ = ∑ i, volume (S i) := tsum_fintype _
      _ ≤ ∑ _ : ι, ENNReal.ofReal (C/N) := Finset.sum_le_sum fun i _ => hEach i
      _ = ENNReal.ofReal ((Fintype.card ι:ℝ)*(C/N)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        simp
      _ < _ := by
        rw [hVol]
        exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hp)).mpr hStrict
  obtain ⟨z,hz,hAvoid⟩ := not_subset.mp (fun h => hSmall.not_ge (measure_mono h))
  let b : TransversePhase := ![z.1,z.2]
  refine ⟨b,fun j => ?_,?_⟩
  · fin_cases j
    · exact hz.1
    · exact hz.2
  · intro i m hDanger d hd a₀ ha₀ hell hHi
    ext1 x
    let H := paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
      hG hGsym d ha₀ hell b 0 E L 0
    change firstChannelL2Projection m (H.starProjection x) = 0
    by_contra hNZ
    apply hAvoid
    exact mem_iUnion.mpr ⟨i,⟨⟨hz.1.1,hz.1.2.le⟩,⟨hz.2.1,hz.2.2.le⟩,m,hDanger,d,hd,a₀,ha₀,hell,
        hHi,H.starProjection x,H.starProjection_apply_mem x,hNZ⟩⟩

end PeriodicAcoustic.Class41
