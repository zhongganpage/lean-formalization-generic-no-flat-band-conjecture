import PeriodicAcoustic.Class42LayeredSlowOmittedRows
import PeriodicAcoustic.Class41LayeredShiftClearance

/-! A single measurable phase set controls any finite family of smooth,
mean-zero slow row envelopes at high energy. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff ENNReal Topology

namespace PeriodicAcoustic.Class42

open Class37 Class38 Class41 Class43 Class44

attribute [local instance] circleHaarMeasureSpace

private def fourierTruncation (γ : C(UnitAddCircle,ℂ)) (S : Finset ℤ) : C(UnitAddCircle,ℂ) :=
  ∑ n ∈ S, fourierCoeff γ n • fourier n

private theorem exists_firstChannelMultiplier_truncation
    (γ : C(UnitAddCircle,ℂ)) (hγ : Summable (fourierCoeff γ)) (h₀ : fourierCoeff γ 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℤ, 0 ∉ S ∧ ‖firstChannelMultiplier γ-firstChannelMultiplier (fourierTruncation γ S)‖ < ε := by
  let u (n : ℤ) := fourierCoeff γ n • characterL2Mul (firstChannelCharacter n)
  have ht : Tendsto (fun S : Finset ℤ => ∑ n ∈ S, u n) atTop (𝓝 (firstChannelMultiplier γ)) :=
    hasSum_firstChannelMultiplier γ hγ
  obtain ⟨S,hS⟩ := (ht.eventually (Metric.ball_mem_nhds _ hε)).exists
  have hSum : (∑ n ∈ S.erase 0, u n) = ∑ n ∈ S, u n := by
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro n hn hnot
    have hn₀ : n = 0 := by
      by_contra hne
      exact hnot (Finset.mem_erase.mpr ⟨hne,hn⟩)
    simp [u,hn₀,h₀]
  have hPoly : firstChannelMultiplier (fourierTruncation γ (S.erase 0)) = ∑ n ∈ S.erase 0, u n := by
    let I := ContinuousLinearMap.id ℂ CellL2
    simpa only [I,u,fourierTruncation,layeredShellBridge,ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id]
      using layeredShellBridge_finset_fourier_eq I I I (S.erase 0) (fourierCoeff γ)
  refine ⟨S.erase 0,Finset.notMem_erase _ _,?_⟩
  rw [hPoly,hSum,norm_sub_rev]
  simpa only [Metric.mem_ball,dist_eq_norm] using hS

private theorem layeredShellBridge_sub_norm_le
    (P M : CellL2 →L[ℂ] CellL2) (hP : ‖P‖ ≤ 1)
    (γ ψ : C(UnitAddCircle,ℂ)) :
    ‖layeredShellBridge P P M γ-layeredShellBridge P P M ψ‖ ≤
      ‖M‖*‖firstChannelMultiplier γ-firstChannelMultiplier ψ‖ := by
  let W := firstChannelMultiplier γ-firstChannelMultiplier ψ
  have hEq : layeredShellBridge P P M γ-layeredShellBridge P P M ψ =
      P.comp (M.comp (W.comp P)) := by
    ext u : 1
    simp [layeredShellBridge,W,ContinuousLinearMap.comp_apply]
  rw [hEq]
  calc
    _ ≤ ‖P‖*(‖M‖*(‖W‖*‖P‖)) := by
      refine (P.opNorm_comp_le _).trans ?_
      refine mul_le_mul_of_nonneg_left ((M.opNorm_comp_le _).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (W.opNorm_comp_le _) (norm_nonneg _)
    _ ≤ 1*(‖M‖*(‖W‖*1)) := by gcongr
    _ = _ := by rw [mul_one,one_mul]

set_option maxHeartbeats 2000000 in
/-- Every finite family of smooth zero-mean slow rows has arbitrarily
small physical shell norms outside the same measurable half-area set.
The family and the energy threshold are fixed before choosing a phase
or a padded axial coefficient. -/
theorem exists_layeredSlowRows_badPhase_of_highEnergy
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmax Flo Fhi L : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hL : 0 ≤ L)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {R : Type*} [Fintype R] (γ : R → C(UnitAddCircle,ℂ))
    (hγ : ∀ r, ContDiff ℝ ∞ (fun x : ℝ => γ r (x : UnitAddCircle)))
    (h₀ : ∀ r, fourierCoeff (γ r) 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ E₀ ≥ 1, ∀ E ≥ E₀, ∃ bad : Set (ℝ × ℝ), MeasurableSet bad ∧
      volume bad ≤ ENNReal.ofReal ((2*Real.pi)^2/2) ∧
      ∀ b ∈ Ioc 0 (2*Real.pi) ×ˢ Ioc 0 (2*Real.pi), b ∉ bad →
        ∀ d ≥ 0, ∀ (a : ℝ) (ha : 0 < a)
          (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a),
          E+L < d*(2*Real.pi)^2 →
          let G := layeredTransverseMatrix B 0 F
          let A := stationaryField (fun _ => d) G 0
          let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
          let P := (paddedTransverseRowShell G hG hGsym d ha hell ![b.1,b.2] 0 E L 0).starProjection
          let M := fieldEntryCLM A hA 1 1
          ∀ r, ‖layeredShellBridge P P M (γ r)‖ ≤ ε := by
  classical
  let τ := ε/(2*(Bmax+1))
  have hτ : 0 < τ := div_pos hε (by positivity)
  choose S hS hTrunc using fun r => exists_firstChannelMultiplier_truncation
    (γ r) (smooth_layerEnvelope_summable_fourierCoeff (γ r) (hγ r)) (h₀ r) hτ
  let A := ∑ r : R, ∑ n ∈ S r, ‖fourierCoeff (γ r) n‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  let Q := ∑ r : R, ∑ n ∈ S r, |(n:ℝ)|
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let δ := ε/(2*(A+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  let p := 2*Real.pi
  let η := p^2/2
  have hη : 0 < η := by dsimp only [η,p]; positivity
  obtain ⟨E₀,hE₀,hGood⟩ := exists_layeredSlowShift_badPhase_of_highEnergy F B hF hB hFs hBs
    hFlo hFbounds hBmaxPos hB0 hBmax hL hG hGsym hG₀ hQ hδ hη
  refine ⟨E₀,hE₀,?_⟩
  intro E hE
  obtain ⟨bad,hBad,hArea,hHop⟩ := hGood E hE
  let box := Ioc 0 p ×ˢ Ioc 0 p
  have hBox : MeasurableSet box := measurableSet_Ioc.prod measurableSet_Ioc
  have hRaw : volume (bad ∩ box) ≤ ENNReal.ofReal ((2*Real.pi)^2/2) := by
    rw [Measure.prod_restrict,Measure.restrict_apply hBad] at hArea
    exact hArea
  refine ⟨bad ∩ box,hBad.inter hBox,hRaw,?_⟩
  intro b hb hNot d hd a ha hell hPad G D hD P M r
  have hOut : b ∉ bad := fun hm => hNot ⟨hm,hb⟩
  have hM : ‖M‖ ≤ Bmax := by
    apply fieldEntryCLM_norm_le_of_ae_bound _ _ _ _ hBmaxPos.le
    apply Eventually.of_forall
    intro x
    have hx : D x 1 1 = B (x 2) := by
      change paddedTransverseMatrix d (G (transversePoint x)) (0 : Fin 2).succ (0 : Fin 2).succ = _
      rw [paddedTransverseMatrix_succ_succ]
      rfl
    rw [hx,abs_of_nonneg (hB0 _)]
    exact hBmax _
  have hP : ‖P‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact Submodule.norm_starProjection_apply_le _ _
  have hPhase : shiftedTransversePhase (![b.1,b.2] : TransversePhase) 0 0 = ![b.1,b.2] := by
    funext i
    simp [shiftedTransversePhase]
  have hPReal :
      P = realFibreSpectralShellProjection D hD a ha hell
        (stationaryField_symmetric (fun _ => d) G 0 hGsym) (linkedPhase ![b.1,b.2] 0 0) (E-L) (E+L) :=
    congrArg (fun y => realFibreSpectralShellProjection D hD a ha hell
      (stationaryField_symmetric (fun _ => d) G 0 hGsym) (linkedPhase y 0 0) (E-L) (E+L)) hPhase
  have hδA : δ*A ≤ ε/2 := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2*(A+1))).mpr
    linarith only [hε]
  have hτB : Bmax*τ ≤ ε/2 := by
    dsimp only [τ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2*(Bmax+1))).mpr
    linarith only [hε]
  let ψ := fourierTruncation (γ r) (S r)
  have hTail : ‖layeredShellBridge P P M (γ r)-layeredShellBridge P P M ψ‖ ≤ ε/2 := by
    refine (layeredShellBridge_sub_norm_le P M hP _ _).trans ((mul_le_mul hM
      (hTrunc r).le (norm_nonneg _) hBmaxPos.le).trans hτB)
  have hFin : ‖layeredShellBridge P P M ψ‖ ≤ ε/2 := by
    refine (layeredShellBridge_finset_fourier_opNorm_le P P M (S r) (fourierCoeff (γ r))
      (δ := δ) ?_).trans ?_
    · intro n hn
      have hn₀ : n ≠ 0 := fun he => hS r (he ▸ hn)
      have hnQ : |(n:ℝ)| ≤ Q :=
        (Finset.single_le_sum (f := fun i : ℤ => |(i:ℝ)|) (fun _ _ => abs_nonneg _) hn).trans
          (Finset.single_le_sum (f := fun t : R => ∑ i ∈ S t, |(i:ℝ)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r))
      rw [hPReal]
      exact hHop b hOut d hd a ha hell hPad n hn₀ hnQ
    · have hSum : (∑ n ∈ S r, ‖fourierCoeff (γ r) n‖) ≤ A :=
        Finset.single_le_sum (f := fun t : R => ∑ n ∈ S t, ‖fourierCoeff (γ t) n‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ r)
      exact (mul_le_mul_of_nonneg_left hSum hδ.le).trans hδA
  calc
    _ = ‖(layeredShellBridge P P M (γ r)-layeredShellBridge P P M ψ)+layeredShellBridge P P M ψ‖ := by
      rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith only [hTail,hFin])

end PeriodicAcoustic.Class42
