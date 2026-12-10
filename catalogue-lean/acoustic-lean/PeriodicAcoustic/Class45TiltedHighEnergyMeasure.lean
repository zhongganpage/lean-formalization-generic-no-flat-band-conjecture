import PeriodicAcoustic.Class45TiltedShellIncidence
import PeriodicAcoustic.Class45TiltedPhaseSelection
import PeriodicAcoustic.Class41EnergyPhaseJoint
import PeriodicAcoustic.Class41LayeredChannelOptical

/-! Above the potential barrier, the shifted diagonal shell witness
gives a measurable exceptional set for the actual mixed layered fibre. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff ENNReal

namespace PeriodicAcoustic.Class45

open Class35 Class37 Class38 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem shell_congr
    {A B : Field} (heq : A = B) {hA : BoundedField A} {hB : BoundedField B}
    {a : ℝ} {ha : 0 < a} {hAell : RealElliptic A a} {hBell : RealElliptic B a}
    {hAs : ∀ x i j, A x i j = A x j i} {hBs : ∀ x i j, B x i j = B x j i}
    {k l : Phase} (hk : k = l) (lo hi : ℝ) :
    realFibreSpectralShell A hA a ha hAell hAs k lo hi =
      realFibreSpectralShell B hB a ha hBell hBs l lo hi := by
  subst B
  subst l
  rfl

private theorem diagonalTilt (d : ℝ) (B F : UnitAddCircle → ℝ) :
    tiltedLayeredField (fun _ => d) B F 0 =
      stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0 := by
  have hB : (fun z => B z+(0:ℝ)^2*F z) = B := by funext z; simp
  have hJ : (fun z => (0:ℝ)*F z) = (0 : UnitAddCircle → ℝ) := by funext z; simp
  rw [tiltedLayeredField,hB,hJ]

private theorem tiltedEnergyEnvelope_measure_le (F B : ℝ → ℝ)
    {Bmax Flo Fhi p E K : ℝ} (hF : Continuous F) (hB : Continuous B) (hFlo : 0 < Flo)
    (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax)
    (hp : 0 < p) (hE : 0 < E) (hK : 0 ≤ K) (hLarge : 4*Fhi*K ≤ E)
    {J : Set ℝ} (hJ : MeasurableSet J) (hRange : ∀ q ∈ J, q^2*Bmax ≤ E/2)
    (c : ℝ) :
    volume (shearedLayeredPhaseBad p (fun q => c*q)
      (layeredEnergyPhaseEnvelope F B p E K J)) ≤
        ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi)))*volume J := by
  let H := layeredEnergyPhaseEnvelope F B p E K J
  let C := ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi)))
  have hH : MeasurableSet H :=
    measurableSet_layeredEnergyPhaseEnvelope F B p E K hF hB
      (fun z => (hFlo.trans_le (hFbounds z).1).ne') hJ
  refine (volume_shearedLayeredPhaseBad_le hp (fun q => c*q)
    (measurable_const.mul measurable_id) hH).trans ?_
  rw [Measure.prod_apply_symm hH]
  calc
    _ ≤ ∫⁻ q, J.indicator (fun _ => C) q := by
      apply lintegral_mono
      intro q
      change (volume.restrict (Ioc 0 p)) ((fun b : ℝ => (b,q)) ⁻¹' H) ≤ J.indicator (fun _ => C) q
      by_cases hq : q ∈ J
      · rw [indicator_of_mem hq]
        have hsection : (fun b : ℝ => (b,q)) ⁻¹' H =
          {b ∈ Ioc (0:ℝ) p | ∃ j : ℤ,
            |(b+p*(j:ℝ))^2-E*opticalLength F (layeredEnergyWeight B (q^2/E))^2| ≤ K} := by
          ext b
          change q ∈ J ∧ _ ↔ _
          simp only [hq,true_and]
          rfl
        rw [hsection]
        exact (Measure.restrict_apply_le _ _).trans
          (volume_layeredEnergy_freePhases_le F B hF hB hFlo hFbounds hB0 hBmax hp hK hE
            (hRange q hq) hLarge)
      · rw [indicator_of_notMem hq]
        have hsection : (fun b : ℝ => (b,q)) ⁻¹' H = ∅ := by
          exact eq_empty_iff_forall_notMem.mpr fun b hb => hq hb.1
        rw [hsection,measure_empty]
    _ = _ := by rw [lintegral_indicator hJ,lintegral_const,Measure.restrict_apply_univ]

set_option maxHeartbeats 1200000 in
/-- A measurable high-energy phase envelope for the actual mixed
layered shell, of size its unfolded momentum measure times the optical
section width. All bounds are uniform in the axial padding. -/
theorem exists_tiltedPhysicalHighEnergy_measure_bound
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    {Bmax Flo Fhi L : ℝ}
    (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hL : 0 ≤ L)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ E : ℝ, 0 < E → 4*Fhi*K ≤ E →
      ∀ (J : Set ℝ), MeasurableSet J → (∀ q ∈ J, q^2*Bmax ≤ E/2) → ∀ c : ℝ,
      ∃ S : Set (ℝ × ℝ), MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi)))*volume J ∧
        ∀ (z : ℝ × ℝ), z.1 ∈ Ioc 0 (2*Real.pi) → z.2 ∈ Ioc 0 (2*Real.pi) →
          ∀ m : ℤ, z.1+2*Real.pi*(m:ℝ) ∈ J →
          ∀ (d : ℝ), 0 ≤ d → E+L < d*(2*Real.pi)^2 →
          ∀ {a a₀ : ℝ} (ha : 0 < a) (_ha₀ : 0 < a₀)
            (hell : RealElliptic (tiltedLayeredField (fun _ => d) B F c) a)
            (_hell₀ : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a₀)
            (hA : BoundedField (tiltedLayeredField (fun _ => d) B F c))
            (hAs : ∀ x i j, tiltedLayeredField (fun _ => d) B F c x i j =
              tiltedLayeredField (fun _ => d) B F c x j i),
            ∀ x ∈ realFibreSpectralShell (tiltedLayeredField (fun _ => d) B F c)
              hA a ha hell hAs (linkedPhase ![z.1,z.2] 0 0) (E-L) (E+L),
              firstChannelL2Projection m x ≠ 0 → z ∈ S := by
  obtain ⟨K,hK,hWitness⟩ := exists_layeredPhysicalShell_freeRadius B F hB hF hBs hFs
    hFlo hFbounds hBmaxPos hB0 hBmax hL hG hGsym hG₀
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp only [p]; positivity
  let F' (z : ℝ) := F (z : UnitAddCircle)
  let B' (z : ℝ) := B (z : UnitAddCircle)
  refine ⟨K,hK,fun E hE hEL J hJ hRange c => ?_⟩
  let H := layeredEnergyPhaseEnvelope F' B' p E K J
  have hH : MeasurableSet H :=
    measurableSet_layeredEnergyPhaseEnvelope F' B' p E K hFs.continuous hBs.continuous
      (fun z => (hFlo.trans_le (hFbounds z).1).ne') hJ
  refine ⟨shearedLayeredPhaseBad p (fun q => c*q) H,
    shearedLayeredPhaseBad_measurable p (fun q => c*q) (measurable_const.mul measurable_id) hH,
    tiltedEnergyEnvelope_measure_le F' B' hFs.continuous hBs.continuous hFlo
      (fun z => hFbounds z) (fun z => hB0 z) (fun z => hBmax z) hp hE hK.le hEL hJ hRange c,?_⟩
  intro z hz₁ hz₂ m hq d hd hPad a a₀ ha ha₀ hell hell₀ hA hAs x hx hm
  let q := z.1+p*(m:ℝ)
  let η := z.2+c*q
  let b' : TransversePhase := ![z.1,η]
  let G := layeredTransverseMatrix B 0 F
  let A₀ := stationaryField (fun _ => d) G 0
  let A' := tiltedLayeredField (fun _ => d) B F 0
  let k := linkedPhase ![z.1,z.2] 0 0
  have hEq : A' = A₀ := diagonalTilt d B F
  let hb := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
  let hbS := stationaryField_symmetric (fun _ => d) G 0 hGsym
  have hA' : BoundedField A' := hEq.symm ▸ hb
  have hAs' : ∀ x i j, A' x i j = A' x j i := hEq.symm ▸ hbS
  have hell' : RealElliptic A' a₀ := hEq.symm ▸ hell₀
  have hMem := tiltedShell_firstChannel_mem_diagonalShell d B F c hA hA' ha ha₀
    hell hell' hAs hAs' k m (E-L) (E+L) hx
  have hPhase : tiltedChannelPhase k c m = linkedPhase (shiftedTransversePhase b' 0 0) 0 0 := by
    have h1 (a : ℝ) (f : Fin 2 → ℝ) : Fin.cases a f 1 = f 0 := rfl
    have h2 (a : ℝ) (f : Fin 2 → ℝ) : Fin.cases a f 2 = f 1 := rfl
    funext i
    fin_cases i <;>
      simp [k,q,η,b',p,tiltedChannelPhase,linkedPhase,shiftedTransversePhase,h1,h2,add_comm]
  have hShell := shell_congr hEq (hA := hA') (hB := hb) (ha := ha₀) (hAell := hell') (hBell := hell₀)
    (hAs := hAs') (hBs := hbS) hPhase (E-L) (E+L)
  have hx₀ : firstChannelL2Projection m x ∈ paddedTransverseRowShell G hG hGsym
      d ha₀ hell₀ b' 0 E L 0 := by
    rw [hShell] at hMem
    exact hMem
  have hm₀ : firstChannelL2Projection m (firstChannelL2Projection m x) ≠ 0 := by
    rwa [firstChannelL2Projection_idempotent]
  have hqRange : (b' 0+2*Real.pi*(m:ℝ))^2*Bmax ≤ E/2 := hRange q hq
  obtain ⟨j,hj⟩ := hWitness E hE b' m hqRange d hd a₀ ha₀ hell₀ hPad _ hx₀ hm₀
  obtain ⟨ell,hEll⟩ := exists_tiltedPhaseRepresentative hp z.2 q c
  apply mem_shearedLayeredPhaseBad_of_channel (fun q => c*q) hz₁ hz₂ m ell hEll
  refine ⟨hq,hEll,j-ell,?_⟩
  change |(η+p*(j:ℝ))^2-E*opticalLength F' (layeredEnergyWeight B' (q^2/E))^2| ≤ K at hj
  change |(z.2+p*(ell:ℝ)+c*q+p*((j-ell:ℤ):ℝ))^2-
    E*opticalLength F' (layeredEnergyWeight B' (q^2/E))^2| ≤ K
  have hZ : z.2+p*(ell:ℝ)+c*q+p*((j-ell:ℤ):ℝ) = η+p*j := by
    simp only [η,Int.cast_sub]
    ring
  rwa [hZ]

end PeriodicAcoustic.Class45

