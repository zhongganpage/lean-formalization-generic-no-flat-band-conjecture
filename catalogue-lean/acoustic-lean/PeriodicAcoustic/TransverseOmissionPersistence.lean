import PeriodicAcoustic.Class35Crossing
import PeriodicAcoustic.RealFlatness
import Mathlib.MeasureTheory.Function.Jacobian

/-! Transverse omission persists on an open dense set of phases once
one transverse omission is known. The exceptional set has measure zero. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Topology

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace

private abbrev B := Fin 2 → ℝ

private def padPhase : B →L[ℝ] Phase :=
  ContinuousLinearMap.pi (Fin.cases (0 : B →L[ℝ] ℝ) (fun j => ContinuousLinearMap.proj j))

private theorem padPhase_eq (b : B) : padPhase b = linkedPhase b 0 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change b j = b j - (0 : B) j * 0
    simp

private theorem exists_padded_transverse_realization (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : B), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j)) (E : ℝ) :
    ∃ A : Field, BoundedField A ∧ ∃ a > 0, RealElliptic A a ∧
      ∀ b : B, Present A (padPhase b) E ↔ TransversePresent G b E := by
  let a₀ := (max E 0 + 1)/(2*Real.pi)^2
  have hν : 0 < (2*Real.pi)^2 := by positivity
  have ha₀ : 0 < a₀ := div_pos (by have h := le_max_right E 0; linarith) hν
  let A := stationaryField (fun _ => a₀) G 0
  have hA : ∀ i j, Continuous (fun x => A x i j) :=
    stationaryField_continuous _ G 0 continuous_const hG
  obtain ⟨a,ha,hell⟩ := (positiveField_iff_uniform hA).mp
    (Class35.stationaryField_positive _ G 0 (fun _ => ha₀) hGpos)
  have hG₀ (y : TransverseCell) (z : B) : 0 ≤ ∑ i, ∑ j, G y i j * (z i * z j) := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hGpos y z hz).le
  have hE : E < a₀*(2*Real.pi)^2 := by
    dsimp [a₀]
    rw [div_mul_cancel₀ _ hν.ne']
    have h := le_max_left E 0
    linarith
  refine ⟨A,continuous_boundedField hA,a,ha,hell,fun b => ?_⟩
  rw [padPhase_eq]
  exact stationaryField_present_iff_transverse_below (fun _ => a₀) G b 0
    continuous_const (fun _ => ha₀.le) hG hGsym hG₀
    (axialSliceThreshold_ge continuous_const ha₀.le (fun _ => le_rfl)) hE

private theorem transverse_localDet (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (heq : ∀ b : B, Present A (padPhase b) E ↔ TransversePresent G b E) (b : B) :
    ∃ U : Set B, b ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
      ∃ f : B → ℂ, AnalyticOnNhd ℝ f U ∧ ∀ q ∈ U, TransversePresent G q E ↔ f q = 0 := by
  obtain ⟨N,hN⟩ := exists_isUnit_fixedExteriorCompression A hA a ha hell E (padPhase b)
  obtain ⟨U,hb,hU,_,f,hf,htest⟩ := local_det_of_unit_high A hA E (padPhase b) (modeCube N) hN
  have hpre := hU.preimage padPhase.continuous
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp hpre b hb
  refine ⟨Metric.ball b ε,Metric.mem_ball_self hε,Metric.isOpen_ball,(convex_ball b ε).isPreconnected,
    f ∘ padPhase,fun q hq => (hf (padPhase q) (hs hq)).comp (padPhase.analyticAt q),?_⟩
  exact fun q hq => (heq q).symm.trans (htest (padPhase q) (hs hq))

/-- An omitted energy is omitted throughout some neighborhood of that phase. -/
theorem isOpen_transverseOmitted (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j)) (E : ℝ) :
    IsOpen {b : Fin 2 → ℝ | ¬ TransversePresent G b E} := by
  obtain ⟨A,hA,a,ha,hell,heq⟩ := exists_padded_transverse_realization G hG hGsym hGpos E
  have hs : {b : B | ¬ TransversePresent G b E} = padPhase ⁻¹' {k | ¬ Present A k E} := by
    ext b
    exact (heq b).symm.not
  rw [hs]
  exact (isOpen_phases_omitting A hA a ha hell E).preimage padPhase.continuous

/-- A single transverse omission forces an omission in every nonempty
open transverse phase set. -/
theorem exists_transverse_omitted_in_open (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j)) (E : ℝ)
    (homit : ∃ b₀, ¬ TransversePresent G b₀ E)
    (U : Set (Fin 2 → ℝ)) (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ b ∈ U, ¬ TransversePresent G b E := by
  obtain ⟨A,hA,a,ha,hell,heq⟩ := exists_padded_transverse_realization G hG hGsym hGpos E
  obtain ⟨b₀,hb₀⟩ := homit
  let S : Set B := {b | TransversePresent G b E}
  by_contra! h
  have hS : (interior S).Nonempty := hn.mono
    (interior_maximal (show U ⊆ S from h) hU)
  have hfull := analytic_zero_locus_of_nonempty_interior S
    (transverse_localDet A hA a ha hell E G heq) hS
  exact hb₀ (show b₀ ∈ S from hfull.symm ▸ mem_univ b₀)

/-- The present phases at a prescribed energy have two-dimensional
Lebesgue measure zero whenever one phase omits that energy. -/
theorem volume_transversePresent_eq_zero_of_omitted (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j)) (E : ℝ)
    (homit : ∃ b₀, ¬ TransversePresent G b₀ E) :
    volume {b : Fin 2 → ℝ | TransversePresent G b E} = 0 := by
  obtain ⟨A,hA,a,ha,hell,heq⟩ := exists_padded_transverse_realization G hG hGsym hGpos E
  obtain ⟨b₀,hb₀⟩ := homit
  let S : Set B := {b | TransversePresent G b E}
  have hS : IsClosed S := isOpen_compl_iff.mp (isOpen_transverseOmitted G hG hGsym hGpos E)
  let F (p : ℝ × ℝ) : B := ![b₀ 0 + p.2,b₀ 1 + p.2*p.1]
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [F] <;> fun_prop
  have hline (s t : ℝ) : F (s,t) = b₀+t • (![1,s] : B) := by
    funext i
    fin_cases i <;> simp [F,Pi.add_apply,smul_eq_mul]
  have hsection (s : ℝ) : (volume : Measure ℝ) ((Prod.mk s) ⁻¹' (F ⁻¹' S)) = 0 := by
    let d : B := ![1,s]
    have he : (Prod.mk s) ⁻¹' (F ⁻¹' S) =
        {t : ℝ | Present A (padPhase b₀ + t • padPhase d) E} := by
      ext t
      change TransversePresent G (F (s,t)) E ↔ _
      rw [hline,← heq, map_add, map_smul]
      rfl
    rw [he]
    have hdisc := Class35.isDiscrete_presentOn_line_of_omitted A hA ha hell E (padPhase b₀) (padPhase d)
      ⟨0,by simpa using (heq b₀).not.mpr hb₀⟩
    exact ((HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc).measure_zero _
  have hmeas := hS.measurableSet.preimage hF.measurable
  have hprod : (volume : Measure (ℝ × ℝ)) (F ⁻¹' S) = 0 := by
    change (volume.prod volume) (F ⁻¹' S) = 0
    rw [Measure.prod_apply hmeas]
    simp only [hsection,lintegral_zero]
  let H (p : B) : B := F (p 0,p 1)
  have hdiff : Differentiable ℝ H := by
    intro x
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> dsimp [H,F] <;> fun_prop
  have hH : volume (H ⁻¹' S) = 0 := by
    let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
    have hme := (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).measure_preimage hmeas.nullMeasurableSet
    change volume (e ⁻¹' (F ⁻¹' S)) = 0
    exact hme.trans hprod
  have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (volume : Measure B) hdiff.differentiableOn hH
  let Z : Set B := (fun b : B => b 0) ⁻¹' {b₀ 0}
  have hZ : volume Z = 0 := Measure.pi_eval_preimage_null (fun _ : Fin 2 => (volume : Measure ℝ))
    (measure_singleton _)
  apply measure_mono_null (t := H '' (H ⁻¹' S) ∪ Z) _ (measure_union_null hnull hZ)
  intro b hb
  by_cases hb' : b 0 = b₀ 0
  · exact Or.inr hb'
  let t := b 0-b₀ 0
  let s := (b 1-b₀ 1)/t
  have ht : t ≠ 0 := sub_ne_zero.mpr hb'
  have he : H (![s,t] : B) = b := by
    funext i
    fin_cases i
    · dsimp [H,F,t]
      ring
    · change b₀ 1 + t*s = b 1
      have hs : t*s = b 1-b₀ 1 := by
        dsimp only [s]
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ ht]
      rw [hs]
      ring
  refine Or.inl ⟨![s,t],?_,he⟩
  change H (![s,t] : B) ∈ S
  rwa [he]

/-- One transverse omission permits simultaneous omission after any
countable family of phase translations, within any nonempty open region. -/
theorem exists_common_transverse_omitted_in_open {ι : Type*} [Countable ι]
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j)) (E : ℝ)
    (homit : ∃ b₀, ¬ TransversePresent G b₀ E) (offset : ι → Fin 2 → ℝ)
    (U : Set (Fin 2 → ℝ)) (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ b ∈ U, ∀ j, ¬ TransversePresent G (b+offset j) E := by
  let S : Set B := {b | TransversePresent G b E}
  let T (j : ι) : Set B := (fun b => b+offset j) ⁻¹' S
  have hS : MeasurableSet S :=
    (isOpen_compl_iff.mp (isOpen_transverseOmitted G hG hGsym hGpos E)).measurableSet
  have hSnull : volume S = 0 := volume_transversePresent_eq_zero_of_omitted G hG hGsym hGpos E homit
  have hT (j : ι) : volume (T j) = 0 :=
    ((measurePreserving_add_right (volume : Measure B) (offset j)).measure_preimage
      hS.nullMeasurableSet).trans hSnull
  have hnull : volume (⋃ j, T j) = 0 := measure_iUnion_null_iff.mpr hT
  by_contra! h
  have hcover : U ⊆ ⋃ j, T j := by
    intro b hb
    obtain ⟨j,hj⟩ := h b hb
    exact mem_iUnion.mpr ⟨j,hj⟩
  exact (hU.measure_pos (μ := (volume : Measure B)) hn).ne' (measure_mono_null hcover hnull)

end PeriodicAcoustic.Class43
