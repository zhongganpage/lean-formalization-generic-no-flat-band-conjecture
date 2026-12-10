import PeriodicAcoustic.AnalyticNullProjections
import PeriodicAcoustic.FourierGap
import Mathlib.MeasureTheory.Constructions.Pi

/-! Null sets of energies and the full three-dimensional phase projection.
An implicit graph uses the energy and two transverse phase coordinates. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PeriodicAcoustic

private theorem null_image_of_local {P Y : Type*} [TopologicalSpace P] [SecondCountableTopology P]
    [MeasurableSpace Y] (μ : Measure Y) (S : Set P) (f : P → Y)
    (h : ∀ p ∈ S, ∃ U ∈ 𝓝 p, μ (f '' (S ∩ U)) = 0) : μ (f '' S) = 0 := by
  choose U hU hn using h
  obtain ⟨C,hC,hcov⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hU
  apply measure_mono_null (t := ⋃ x ∈ C, f '' (S ∩ U x x.2)) _
    ((measure_biUnion_null_iff hC).mpr (fun x _ => hn x x.2))
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨x,hx,hm⟩ := mem_iUnion₂.mp (hcov hp)
  exact mem_iUnion₂.mpr ⟨x,hx,p,⟨hp,hm⟩,rfl⟩

/-- A null three-dimensional set of graph parameters has null physical
phase image even along a spectral relation with arbitrarily high contact
orders in the remaining phase coordinate. -/
theorem phaseGraph_null_of_analytic_order (S : Set (Phase × ℝ)) (D : Phase × ℝ → ℝ)
    (hD : ∀ p ∈ S, AnalyticAt ℝ D p) (hz : ∀ p ∈ S, D p = 0)
    (hfin : ∀ p ∈ S, ∃ m, phaseJet D m p ≠ 0)
    (K : Phase × ℝ → Phase) (hK : Differentiable ℝ K) (N : Set Phase) (hN : volume N = 0) :
    volume (K '' (S ∩ Prod.fst ⁻¹' N)) = 0 := by
  classical
  let Z (m : ℕ) : Set (Phase × ℝ) :=
    {p | p ∈ S ∧ p.1 ∈ N ∧ phaseJet D m p = 0 ∧ phaseJet D (m+1) p ≠ 0}
  have hcover : S ∩ Prod.fst ⁻¹' N ⊆ ⋃ m, Z m := by
    rintro p ⟨hp,hp'⟩
    let m := Nat.find (hfin p hp)
    have hm : phaseJet D m p ≠ 0 := Nat.find_spec (hfin p hp)
    cases he : m with
    | zero => rw [he] at hm; exact (hm (by simpa [phaseJet] using hz p hp)).elim
    | succ l =>
      have hlt : l < Nat.find (hfin p hp) := by change l < m; omega
      exact mem_iUnion.mpr ⟨l,hp,hp',not_not.mp (Nat.find_min _ hlt),he ▸ hm⟩
  have hn (m : ℕ) : volume (K '' Z m) = 0 := by
    apply null_image_of_local
    rintro p ⟨hp,_,hzero,hne⟩
    have hJ := analyticAt_phaseJet D m (hD p hp)
    let f (t : ℝ) := phaseJet D m (p.1,t)
    have hf : AnalyticAt ℝ f p.2 := hJ.comp (f := fun t : ℝ => (p.1,t)) (analyticAt_const.prod analyticAt_id)
    have hd : deriv f p.2 ≠ 0 := by simpa only [f,phaseJet,iteratedDeriv_succ] using hne
    obtain ⟨g,_,hg,_,hg'⟩ := exists_analytic_implicit_of_slice (phaseJet D m) p.1 p.2 hJ
      _ (hf.differentiableAt.hasDerivAt.hasFDerivAt_equiv hd)
    let V := {x | DifferentiableAt ℝ g x}
    let U := {q : Phase × ℝ | q.1 ∈ V ∧ (phaseJet D m q = 0 → q.2 = g q.1)}
    have hU : U ∈ 𝓝 p := by
      have hv : ∀ᶠ x in 𝓝 p.1, x ∈ V := hg.eventually_analyticAt.mono fun _ h => h.differentiableAt
      filter_upwards [continuousAt_fst.tendsto.eventually hv, hg'] with q hq hi
      exact ⟨hq,fun hh => hi (hh.trans hzero.symm)⟩
    let G (x : Phase) := K (x,g x)
    have hG : DifferentiableOn ℝ G (N ∩ V) := by
      intro x hx
      exact ((hK _).comp x (differentiableAt_id.prodMk hx.2)).differentiableWithinAt
    refine ⟨U,hU,measure_mono_null (t := G '' (N ∩ V)) ?_
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hG
        (measure_mono_null inter_subset_left hN))⟩
    rintro _ ⟨q,⟨hq,hu⟩,rfl⟩
    exact ⟨q.1,⟨hq.2.1,hu.1⟩,congrArg K (Prod.ext rfl (hu.2 hq.2.2.1).symm)⟩
  apply measure_mono_null (t := ⋃ m, K '' Z m) _ (measure_iUnion_null_iff.mpr hn)
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨m,hm⟩ := mem_iUnion.mp (hcover hp)
  exact mem_iUnion.mpr ⟨m,p,hm,rfl⟩

/-- Replace the j-th input by energy and move phase in the direction d. -/
def directionalPhaseDecode (k d : Phase) (j : Fin 3) (p : Phase × ℝ) : Phase × ℝ :=
  (k + Function.update p.1 j 0 + p.2 • d,p.1 j)

def directionalPhaseEncode (k d : Phase) (j : Fin 3) (p : Phase × ℝ) : Phase × ℝ :=
  let t := (p.1 j - k j)/d j
  (Function.update (p.1-k-t • d) j p.2,t)

theorem directionalPhaseDecode_encode (k d : Phase) (j : Fin 3) (hd : d j ≠ 0) (p : Phase × ℝ) :
    directionalPhaseDecode k d j (directionalPhaseEncode k d j p) = p := by
  apply Prod.ext
  · ext i
    by_cases h : i = j
    · subst i
      simp [directionalPhaseDecode,directionalPhaseEncode,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        Function.update_self,div_mul_cancel₀ _ hd]
    · simp [directionalPhaseDecode,directionalPhaseEncode,h,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
  · simp [directionalPhaseDecode,directionalPhaseEncode]

theorem analyticAt_directionalPhaseDecode (k d : Phase) (j : Fin 3) (p : Phase × ℝ) :
    AnalyticAt ℝ (directionalPhaseDecode k d j) p := by
  have hU : AnalyticAt ℝ (fun q : Phase × ℝ => Function.update q.1 j (0 : ℝ)) p := by
    apply analyticAt_pi_iff.mpr
    intro i
    by_cases h : i = j
    · subst i; simpa [Function.update_self] using (analyticAt_const (𝕜 := ℝ) (v := (0 : ℝ)) (x := p))
    · simp only [Function.update_of_ne h]
      exact ((ContinuousLinearMap.proj (R := ℝ) i : Phase →L[ℝ] ℝ).analyticAt p.1).comp
        (f := Prod.fst) ((ContinuousLinearMap.fst ℝ Phase ℝ).analyticAt p)
  exact ((analyticAt_const.add hU).add (((ContinuousLinearMap.snd ℝ Phase ℝ).analyticAt p).smul analyticAt_const)).prod
    (((ContinuousLinearMap.proj (R := ℝ) j : Phase →L[ℝ] ℝ).analyticAt p.1).comp
      ((ContinuousLinearMap.fst ℝ Phase ℝ).analyticAt p))

theorem continuous_directionalPhaseEncode (k d : Phase) (j : Fin 3) :
    Continuous (directionalPhaseEncode k d j) := by
  let t (p : Phase × ℝ) := (p.1 j-k j)/d j
  have ht : Continuous t := (((continuous_apply j).comp continuous_fst).sub continuous_const).div_const _
  exact (((continuous_fst.sub continuous_const).sub (ht.smul continuous_const)).update j continuous_snd).prodMk ht

/-- Actual full-dimensional projection theorem. At each spectral point the
chart and direction can be different. A single locally nonzero fixed-energy
phase germ at that point suffices. -/
theorem volume_phaseProjection_null_of_local_analytic_directions (S : Set (Phase × ℝ))
    (hchart : ∀ p ∈ S, ∃ (D : Phase × ℝ → ℂ) (d : Phase), AnalyticAt ℝ D p ∧
      (∀ᶠ q in 𝓝 p, q ∈ S → D q = 0) ∧ ¬ ∀ᶠ t in 𝓝 (0 : ℝ), D (p.1+t • d,p.2) = 0)
    (N : Set ℝ) (hN : volume N = 0) :
    volume {k : Phase | ∃ E ∈ N, (k,E) ∈ S} = 0 := by
  classical
  let S' : Set (Phase × ℝ) := S ∩ Prod.snd ⁻¹' N
  have hset : {k : Phase | ∃ E ∈ N, (k,E) ∈ S} = Prod.fst '' S' := by
    ext k
    constructor
    · rintro ⟨E,hE,hp⟩; exact ⟨(k,E),⟨hp,hE⟩,rfl⟩
    · rintro ⟨p,⟨hp,he⟩,rfl⟩; exact ⟨p.2,he,hp⟩
  rw [hset]
  apply null_image_of_local
  rintro p ⟨hp,_⟩
  obtain ⟨D,d,hD,hz,hn⟩ := hchart p hp
  have hd : d ≠ 0 := by
    intro he
    apply hn
    filter_upwards with t
    simpa [he] using hz.self_of_nhds hp
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ 0 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hd
    exact ⟨j,hj⟩
  let dec := directionalPhaseDecode p.1 d j
  let enc := directionalPhaseEncode p.1 d j
  let x₀ := Function.update (0 : Phase) j p.2
  have hzero : Function.update x₀ j 0 = (0 : Phase) := by
    ext i; by_cases h : i = j <;> simp [x₀,h]
  have hline (t : ℝ) : dec (x₀,t) = (p.1+t • d,p.2) := by
    simp only [dec,directionalPhaseDecode,hzero,add_zero,x₀,Function.update_self]
  have hcen : dec (x₀,0) = p := by simpa using hline 0
  have henc : enc p = (x₀,0) := by simp [enc,directionalPhaseEncode,x₀]
  have hdec (q : Phase × ℝ) : AnalyticAt ℝ dec q := analyticAt_directionalPhaseDecode .. 
  let G (q : Phase × ℝ) := Complex.normSq (D (dec q))
  have hDc : AnalyticAt ℝ (fun q => D (dec q)) (x₀,0) :=
    (show AnalyticAt ℝ D (dec (x₀,0)) from hcen ▸ hD).comp (f := dec) (hdec _)
  have hG : AnalyticAt ℝ G (x₀,0) := by
    have hr := (Complex.reCLM.analyticAt _).comp hDc
    have hi := (Complex.imCLM.analyticAt _).comp hDc
    exact (hr.mul hr).add (hi.mul hi)
  let f (t : ℝ) := G (x₀,t)
  have hf : AnalyticAt ℝ f 0 := hG.comp (f := fun t : ℝ => (x₀,t)) (analyticAt_const.prod analyticAt_id)
  have hord : analyticOrderAt f 0 ≠ ⊤ := by
    intro hh
    apply hn
    filter_upwards [analyticOrderAt_eq_top.mp hh] with t ht
    change Complex.normSq (D (dec (x₀,t))) = 0 at ht
    rwa [hline,Complex.normSq_eq_zero] at ht
  let m := analyticOrderNatAt f 0
  have hm : phaseJet G m (x₀,0) ≠ 0 :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf |>.mp (Nat.cast_analyticOrderNatAt hord).symm).2
  let V : Set (Phase × ℝ) := {q | AnalyticAt ℝ G q ∧ (dec q ∈ S → G q = 0) ∧ phaseJet G m q ≠ 0}
  have hz' : ∀ᶠ q in 𝓝 (x₀,(0:ℝ)), dec q ∈ S → D (dec q) = 0 :=
    (hdec _).continuousAt.tendsto.eventually (hcen ▸ hz)
  have hV : V ∈ 𝓝 (x₀,0) := by
    filter_upwards [hG.eventually_analyticAt,hz',(analyticAt_phaseJet G m hG).continuousAt.eventually_ne hm]
      with q hg hzq hmq
    exact ⟨hg,fun hh => Complex.normSq_eq_zero.mpr (hzq hh),hmq⟩
  let W := V ∩ dec ⁻¹' S
  let K := fun q : Phase × ℝ => (dec q).1
  have hK : Differentiable ℝ K := fun q => (hdec q).differentiableAt.fst
  let B : Set Phase := (fun x => x j) ⁻¹' N
  have hB : volume B = 0 := Measure.pi_eval_preimage_null (fun _ : Fin 3 => (volume : Measure ℝ)) hN
  have hnull := phaseGraph_null_of_analytic_order W G (fun _ h => h.1.1)
    (fun _ h => h.1.2.1 h.2) (fun _ h => ⟨m,h.1.2.2⟩) K hK B hB
  have hcont : Continuous enc := continuous_directionalPhaseEncode p.1 d j
  have heV : V ∈ 𝓝 (enc p) := by rwa [henc]
  refine ⟨enc ⁻¹' V, hcont.continuousAt.tendsto heV, measure_mono_null ?_ hnull⟩
  rintro _ ⟨q,⟨⟨hs,he⟩,hv⟩,rfl⟩
  have hid : dec (enc q) = q := directionalPhaseDecode_encode p.1 d j hj q
  refine ⟨enc q,⟨⟨hv,?_⟩,?_⟩,congrArg Prod.fst hid⟩
  · change dec (enc q) ∈ S
    rwa [hid]
  · change (enc q).1 j ∈ N
    rw [show (enc q).1 j = q.2 from congrArg Prod.snd hid]
    exact he

end PeriodicAcoustic
