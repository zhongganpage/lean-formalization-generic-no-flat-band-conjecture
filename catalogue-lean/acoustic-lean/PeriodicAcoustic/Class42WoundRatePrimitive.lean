import PeriodicAcoustic.Class42WoundRateIntegral
import PeriodicAcoustic.Class42WoundRateProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! A zero-fast-mean smooth profile has a smooth periodic fast
divergence primitive, obtained by integrating one coordinate at a time. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff Interval

namespace PeriodicAcoustic.Class42

open Class43

attribute [local instance] circleHaarMeasureSpace
local instance (priority := 2000) rateCircleMeasureSpace : MeasureSpace UnitAddCircle :=
  circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private abbrev LiftCell := (Fin 2 ⊕ Fin 3) → ℝ

private def profileLine (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (z : TransverseFastCell) (t : ℝ) : ℝ :=
  F (Function.update z i (t : UnitAddCircle))

private def profileLineMean (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (z : TransverseFastCell) : ℝ :=
  ∫ t in (0:ℝ)..1, profileLine i F z t

private theorem profileLine_continuous (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (hF : Continuous F) (z : TransverseFastCell) : Continuous (profileLine i F z) := by
  apply hF.comp
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    change Continuous (fun t : ℝ => (t : UnitAddCircle))
    exact AddCircle.continuous_mk' (1:ℝ)
  · simpa only [Function.update_of_ne h] using (continuous_const : Continuous (fun _ : ℝ => z j))

private theorem profileLine_periodic (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (z : TransverseFastCell) : Function.Periodic (profileLine i F z) 1 := by
  intro t
  change F (Function.update z i ((t+1 : ℝ) : UnitAddCircle)) =
    F (Function.update z i (t : UnitAddCircle))
  rw [AddCircle.coe_add_period]

private theorem profileLine_lift (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (y : LiftCell) (s : ℝ) :
    profileLine i F (transverseFastProjection y) s =
      F (transverseFastProjection (Function.update y i s)) := by
  unfold profileLine
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [transverseFastProjection]
  · simp [transverseFastProjection,Function.update_of_ne h]

private theorem contDiff_profileLine_lift (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (hF : ContDiff ℝ ∞ (F ∘ transverseFastProjection)) :
    ContDiff ℝ ∞ (fun y : LiftCell × ℝ => profileLine i F (transverseFastProjection y.1) y.2) := by
  have hc : ContDiff ℝ ∞ (fun y : LiftCell × ℝ => Function.update y.1 i y.2) := by
    apply contDiff_pi.mpr
    intro j
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using
        (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : LiftCell × ℝ → ℝ))
    · simp only [Function.update_of_ne h]
      change ContDiff ℝ ∞ ((fun y : LiftCell => y j) ∘ (Prod.fst : LiftCell × ℝ → LiftCell))
      exact (contDiff_apply ℝ ℝ j).comp contDiff_fst
  simp_rw [profileLine_lift]
  exact hF.comp hc

private theorem contDiff_profileLineMean (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (hF : ContDiff ℝ ∞ (F ∘ transverseFastProjection)) :
    ContDiff ℝ ∞ (profileLineMean i F ∘ transverseFastProjection) :=
  contDiff_infty.mpr fun n => contDiff_parameterIntervalIntegral n _
    (contDiff_infty.mp (contDiff_profileLine_lift i F hF) n) 0 1

private theorem profileLineMean_update (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (z : TransverseFastCell) (t : UnitAddCircle) :
    profileLineMean i F (Function.update z i t) = profileLineMean i F z := by
  simp only [profileLineMean,profileLine,Function.update_idem]

private theorem profileLineMean_eq_haar (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (z : TransverseFastCell) :
    profileLineMean i F z = ∫ u : UnitAddCircle, F (Function.update z i u) := by
  change profileLineMean i F z = ∫ u : UnitAddCircle, F (Function.update z i u) ∂AddCircle.haarAddCircle
  have hc := AddCircle.intervalIntegral_preimage (1:ℝ) 0 (fun u => F (Function.update z i u))
  simpa only [zero_add,AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul,
    profileLineMean,profileLine] using hc

private def profileLineIntegral (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (z : TransverseFastCell) (s : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..s, profileLine i F z t

private theorem profileLineIntegral_periodic (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (hF : Continuous F) (hMean : ∀ z, profileLineMean i F z = 0) (z : TransverseFastCell) :
    Function.Periodic (profileLineIntegral i F z) 1 := by
  have hInt (s t : ℝ) := (profileLine_continuous i F hF z).intervalIntegrable s t (μ := volume)
  intro t
  change (∫ s in (0:ℝ)..t+1, profileLine i F z s) = ∫ s in (0:ℝ)..t, profileLine i F z s
  rw [← intervalIntegral.integral_add_adjacent_intervals (hInt 0 t) (hInt t (t+1))]
  have h := (profileLine_periodic i F z).intervalIntegral_add_eq t 0
  rw [zero_add] at h
  exact (congrArg ((∫ s in (0:ℝ)..t, profileLine i F z s) + ·) h).trans
    (by rw [← profileLineMean,hMean,add_zero])

/-- A smooth periodic function with zero average on every coordinate
line admits a smooth periodic primitive in that coordinate. -/
theorem exists_woundProfilePrimitive (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (hF : ContDiff ℝ ∞ (F ∘ transverseFastProjection))
    (hMean : ∀ z, (∫ u : UnitAddCircle, F (Function.update z i u)) = 0) :
    ∃ P : TransverseFastCell → ℝ, ContDiff ℝ ∞ (P ∘ transverseFastProjection) ∧
      ∀ z, woundProfilePartial i P z = F z := by
  have hCont := transverseFastProjection_quotient.continuous_iff.mpr hF.continuous
  have hp := profileLineIntegral_periodic i F hCont (fun z => (profileLineMean_eq_haar i F z).trans (hMean z))
  let P (z : TransverseFastCell) := (hp z).lift (z i)
  have hLift (y : LiftCell) : P (transverseFastProjection y) =
      profileLineIntegral i F (transverseFastProjection y) (y i) := by
    change (hp (transverseFastProjection y)).lift ((y i : ℝ) : UnitAddCircle) = _
    exact Function.Periodic.lift_coe _ _
  refine ⟨P,?_,?_⟩
  · change ContDiff ℝ ∞ (fun y : LiftCell => P (transverseFastProjection y))
    simp_rw [hLift]
    exact (contDiff_parameterIntervalIntegral_to _ (contDiff_profileLine_lift i F hF)).comp
      (contDiff_id.prodMk (contDiff_apply ℝ ℝ i))
  · intro z
    obtain ⟨b,hb⟩ := QuotientAddGroup.mk_surjective (z i)
    have hEq (s : ℝ) : P (z + Pi.single i (s : UnitAddCircle)) =
        profileLineIntegral i F z (b+s) := by
      let w := z + Pi.single i (s : UnitAddCircle)
      have hw : w i = ((b+s : ℝ) : UnitAddCircle) := by
        simp only [w,Pi.add_apply,Pi.single_eq_same,AddCircle.coe_add,hb]
      change (hp w).lift (w i) = _
      rw [hw,Function.Periodic.lift_coe]
      apply intervalIntegral.integral_congr
      intro t _
      unfold profileLine
      congr 1
      funext j
      by_cases h : j = i
      · subst j
        simp only [Function.update_self]
      · simp [w,Function.update_of_ne h,Pi.single_eq_of_ne h]
    have hfc := profileLine_continuous i F hCont z
    have hDeriv : HasDerivAt (profileLineIntegral i F z) (profileLine i F z b) b :=
      intervalIntegral.integral_hasDerivAt_right
        (hfc.intervalIntegrable 0 b) hfc.aestronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
    have hInput : HasDerivAt (fun s : ℝ => b+s) 1 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_add b)
    have hs : HasDerivAt (profileLineIntegral i F z) (profileLine i F z b) ((fun s : ℝ => b+s) 0) := by
      simpa only [add_zero] using hDeriv
    have hd := hs.comp 0 hInput
    simp only [woundProfilePartial,hEq]
    simpa only [Function.comp_def,mul_one,profileLine,hb,Function.update_eq_self] using hd.deriv

private theorem profileLineMean_centered (i : Fin 2 ⊕ Fin 3) (F : TransverseFastCell → ℝ)
    (hF : Continuous F) (z : TransverseFastCell) :
    profileLineMean i (fun w => F w-profileLineMean i F w) z = 0 := by
  change (∫ t in (0:ℝ)..1, profileLine i F z t -
    profileLineMean i F (Function.update z i (t : UnitAddCircle))) = 0
  simp_rw [profileLineMean_update]
  rw [intervalIntegral.integral_sub ((profileLine_continuous i F hF z).intervalIntegrable 0 1)
    intervalIntegrable_const,intervalIntegral.integral_const]
  simp [profileLineMean]

private theorem profileLineMean_second_of_fastMean (F : TransverseFastCell → ℝ)
    (hF : Continuous F)
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, F (transverseFastPoint x u)) = 0)
    (z : TransverseFastCell) :
    (∫ v : UnitAddCircle, profileLineMean (Sum.inl 0) F (Function.update z (Sum.inl 1) v)) = 0 := by
  let x : Cell := z ∘ Sum.inr
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)
  have he : MeasurePreserving e.symm (volume : Measure (UnitAddCircle × UnitAddCircle))
      (volume : Measure TransverseCell) :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm e
  let G (p : UnitAddCircle × UnitAddCircle) := F (transverseFastPoint x (e.symm p))
  have hc : Continuous G := by
    apply hF.comp
    apply continuous_pi
    intro i
    cases i with
    | inl j =>
      fin_cases j
      · exact continuous_fst
      · exact continuous_snd
    | inr j => exact continuous_const
  have hG : Integrable G ((volume : Measure UnitAddCircle).prod volume) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp := he.integral_comp e.symm.measurableEmbedding (fun u => F (transverseFastPoint x u))
  change (∫ p : UnitAddCircle × UnitAddCircle, G p) = ∫ u : TransverseCell, F (transverseFastPoint x u) at hp
  rw [← hMean x,← hp,Measure.volume_eq_prod,integral_prod_symm G hG]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [profileLineMean_eq_haar]
  apply integral_congr_ae
  filter_upwards [] with u
  change F (Function.update (Function.update z (Sum.inl 1) v) (Sum.inl 0) u) =
    F (transverseFastPoint x (e.symm (u,v)))
  congr 1
  funext j
  cases j with
  | inl j =>
    fin_cases j
    · rfl
    · change Function.update (Function.update z (Sum.inl 1) v) (Sum.inl 0) u
        (Sum.inl (1:Fin 2)) = v
      rw [Function.update_of_ne (by decide : (Sum.inl (1:Fin 2) : Fin 2 ⊕ Fin 3) ≠ Sum.inl 0),
        Function.update_self]
  | inr j => simp [Function.update_of_ne,transverseFastPoint,x]

/-- Splitting out the first coordinate mean and integrating the two
terms gives a jointly smooth periodic primitive of the fast divergence. -/
theorem exists_woundProfileFastPrimitive (β : TransverseFastCell → ℝ)
    (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0) :
    ∃ P : Fin 2 → TransverseFastCell → ℝ,
      (∀ j, ContDiff ℝ ∞ (P j ∘ transverseFastProjection)) ∧
      ∀ z, β z = ∑ j, woundProfilePartial (Sum.inl j) (P j) z := by
  let mean₁ := profileLineMean (Sum.inl 0) β
  let F (z : TransverseFastCell) := β z-mean₁ z
  have hβc := transverseFastProjection_quotient.continuous_iff.mpr hβ.continuous
  have hMean₁ : ContDiff ℝ ∞ (mean₁ ∘ transverseFastProjection) := contDiff_profileLineMean (Sum.inl 0) β hβ
  have hF : ContDiff ℝ ∞ (F ∘ transverseFastProjection) := hβ.sub hMean₁
  have hFMean (z : TransverseFastCell) :
      (∫ u : UnitAddCircle, F (Function.update z (Sum.inl 0) u)) = 0 :=
    (profileLineMean_eq_haar (Sum.inl 0) F z).symm.trans (profileLineMean_centered (Sum.inl 0) β hβc z)
  obtain ⟨P₀,hP₀,hD₀⟩ := exists_woundProfilePrimitive (Sum.inl 0) F hF hFMean
  obtain ⟨P₁,hP₁,hD₁⟩ := exists_woundProfilePrimitive (Sum.inl 1) mean₁ hMean₁
    (profileLineMean_second_of_fastMean β hβc hMean)
  refine ⟨![P₀,P₁],fun j => ?_,fun z => ?_⟩
  · fin_cases j
    · exact hP₀
    · exact hP₁
  · rw [Fin.sum_univ_two]
    change β z = woundProfilePartial (Sum.inl 0) P₀ z + woundProfilePartial (Sum.inl 1) P₁ z
    rw [hD₀,hD₁]
    exact (sub_add_cancel (β z) (mean₁ z)).symm

/-- The exact inverse-degree rate for any jointly smooth profile of
zero mean in its two fast variables. -/
theorem exists_woundPairing_rate_of_fastMean
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    (d : ℕ → Cell → ℝ) (hd : ∀ N, BoundedPotential (d N))
    (hWound : ∀ N x, d N x = β (transverseFastPoint x (N • transversePoint x))) :
    ∃ C ≥ 0, ∀ (N : ℕ), 0 < N → ∀ (k : Phase) (v u : FormVector k) (V U : ℝ),
      ‖v.val‖ ≤ V → (∀ i, ‖v.grad i‖ ≤ V) →
      ‖u.val‖ ≤ U → (∀ i, ‖u.grad i‖ ≤ U) →
      ‖inner ℂ v.val (potentialOperator (d N) (hd N) u.val)‖ ≤ C/(N : ℝ)*V*U := by
  obtain ⟨P,hP,hdiv⟩ := exists_woundProfileFastPrimitive β hβ hMean
  exact exists_woundPairing_rate_of_fastPrimitive β P hP hdiv d hd hWound

end PeriodicAcoustic.Class42
