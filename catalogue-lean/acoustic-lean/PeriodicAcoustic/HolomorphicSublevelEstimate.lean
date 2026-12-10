import PeriodicAcoustic.HolomorphicCollisionCounting
import PeriodicAcoustic.RealSublevelEstimate

/-! A nonzero limiting holomorphic germ gives a uniform local quantitative
sublevel estimate for locally uniformly converging holomorphic functions. -/

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace PeriodicAcoustic

private theorem diff_iteratedDeriv_complex {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n f) U := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (ih.analyticOnNhd hU).deriv.differentiableOn

private theorem iteratedDeriv_real_component {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (L : ℂ →L[ℝ] ℝ) (n : ℕ)
    {t : ℝ} (ht : (t : ℂ) ∈ U) :
    iteratedDeriv n (fun x : ℝ => L (f (x : ℂ))) t = L (iteratedDeriv n f (t : ℂ)) := by
  induction n generalizing t with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    have hnear : ∀ᶠ x : ℝ in 𝓝 t, (x : ℂ) ∈ U :=
      (hU.preimage Complex.continuous_ofReal).mem_nhds ht
    have heq : iteratedDeriv n (fun x : ℝ => L (f (x : ℂ))) =ᶠ[𝓝 t]
        (fun x : ℝ => L (iteratedDeriv n f (x : ℂ))) := hnear.mono fun x hx => ih hx
    have hd := (diff_iteratedDeriv_complex hU hf n).hasDerivAt (hU.mem_nhds ht)
    rw [iteratedDeriv_succ,iteratedDeriv_succ,heq.deriv_eq]
    exact (L.hasFDerivAt.comp_hasDerivAt t hd.comp_ofReal).deriv

private theorem diffAt_iteratedDeriv_real_component {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (L : ℂ →L[ℝ] ℝ) (n : ℕ)
    {t : ℝ} (ht : (t : ℂ) ∈ U) :
    DifferentiableAt ℝ (iteratedDeriv n (fun x : ℝ => L (f (x : ℂ)))) t := by
  have hnear : ∀ᶠ x : ℝ in 𝓝 t, (x : ℂ) ∈ U :=
    (hU.preimage Complex.continuous_ofReal).mem_nhds ht
  have heq : iteratedDeriv n (fun x : ℝ => L (f (x : ℂ))) =ᶠ[𝓝 t]
      (fun x : ℝ => L (iteratedDeriv n f (x : ℂ))) :=
    hnear.mono fun _ hx => iteratedDeriv_real_component hU hf L n hx
  have hd := (diff_iteratedDeriv_complex hU hf n).hasDerivAt (hU.mem_nhds ht)
  exact ((L.hasFDerivAt.comp_hasDerivAt t hd.comp_ofReal).differentiableAt).congr_of_eventuallyEq heq

private theorem exists_nonzero_real_component {z : ℂ} (hz : z ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℝ, L z ≠ 0 ∧ ∀ w, |L w| ≤ ‖w‖ := by
  by_cases hr : z.re = 0
  · exact ⟨Complex.imCLM,fun hi => hz (Complex.ext hr hi),Complex.abs_im_le_norm⟩
  · exact ⟨Complex.reCLM,hr,Complex.abs_re_le_norm⟩

/-- On a fixed real interval around a point with a nonzero limiting germ,
all sufficiently late members of the holomorphic family satisfy one power
bound on the Lebesgue measure of their small-value sets. -/
theorem eventually_local_holomorphic_sublevel_bound {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} {s : ℝ}
    (hU : IsOpen U) (hs : (s : ℂ) ∈ U)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (hconv : TendstoLocallyUniformlyOn F f l U)
    (hne : ¬ ∀ᶠ z in 𝓝 (s : ℂ), f z = 0) :
    ∃ a b C γ δ : ℝ, s ∈ Ioo a b ∧ 0 < C ∧ 0 < γ ∧ 0 < δ ∧
      ∀ᶠ i in l, ∀ ε ∈ Ioo 0 δ,
        volume {t ∈ Ioo a b | ‖F i (t : ℂ)‖ ≤ ε} ≤ ENNReal.ofReal (C * ε^γ) := by
  have hf := hconv.differentiableOn hF hU
  have han := hf.analyticOnNhd hU _ hs
  have hord : analyticOrderAt f (s : ℂ) ≠ ⊤ := fun h => hne (analyticOrderAt_eq_top.mp h)
  let m := analyticOrderNatAt f (s : ℂ)
  let d := iteratedDeriv m f (s : ℂ)
  have hd : d ≠ 0 :=
    ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han).mp
      (Nat.cast_analyticOrderNatAt hord).symm).2
  obtain ⟨L,hLd,hL⟩ := exists_nonzero_real_component hd
  let c := |L d|/3
  have hc : 0 < c := div_pos (abs_pos.mpr hLd) (by norm_num)
  have hLc (z w : ℂ) : dist (L z) (L w) ≤ dist z w := by
    simpa only [dist_eq_norm,Real.norm_eq_abs,map_sub] using hL (z-w)
  have hcont := (diff_iteratedDeriv_complex hU hf m).continuousOn.continuousAt (hU.mem_nhds hs)
  have hnear : ∀ᶠ t : ℝ in 𝓝 s, (t : ℂ) ∈ U ∧ dist (iteratedDeriv m f (t : ℂ)) d < c := by
    have hnearU : ∀ᶠ t : ℝ in 𝓝 s, (t : ℂ) ∈ U := (hU.preimage Complex.continuous_ofReal).mem_nhds hs
    exact hnearU.and
      ((hcont.comp Complex.continuous_ofReal.continuousAt).tendsto.eventually (Metric.ball_mem_nhds d hc))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnear
  let a := s-r/2
  let b := s+r/2
  have hab : s ∈ Ioo a b := ⟨sub_lt_self _ (half_pos hr),lt_add_of_pos_right _ (half_pos hr)⟩
  have hgood (t : ℝ) (ht : t ∈ Icc a b) := hball (show t ∈ Metric.ball s r by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [a,b] at ht
    exact ⟨by linarith only [ht.1,hr],by linarith only [ht.2,hr]⟩)
  let K := Complex.ofReal '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKU : K ⊆ U := by
    rintro _ ⟨t,ht,rfl⟩
    exact (hgood t ht).1
  have hclose := Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp
      (tendstoLocallyUniformlyOn_iteratedDeriv hU hF hconv m) K hKU hK) c hc
  let g (i : ι) (t : ℝ) := L (F i (t : ℂ))
  have hcert : ∀ᶠ i in l, (∀ k, DifferentiableOn ℝ (iteratedDeriv k (g i)) (Ioo a b)) ∧
      ∀ t ∈ Ioo a b, c ≤ |iteratedDeriv m (g i) t| := by
    filter_upwards [hF,hclose] with i hi hiClose
    constructor
    · intro k t ht
      exact (diffAt_iteratedDeriv_real_component hU hi L k
        (hgood t (Ioo_subset_Icc_self ht)).1).differentiableWithinAt
    · intro t ht
      have htc := Ioo_subset_Icc_self ht
      have hg := hgood t htc
      rw [show iteratedDeriv m (g i) t = L (iteratedDeriv m (F i) (t : ℂ)) from
        iteratedDeriv_real_component hU hi L m hg.1]
      have hfirst := (hLc _ _).trans_lt (hiClose (t : ℂ) ⟨t,htc,rfl⟩)
      have hsecond := (hLc _ _).trans_lt hg.2
      have hdist := (dist_triangle (L (iteratedDeriv m (F i) (t : ℂ)))
        (L (iteratedDeriv m f (t : ℂ))) (L d)).trans_lt
          (add_lt_add (by simpa only [dist_comm] using hfirst) hsecond)
      rw [dist_comm,Real.dist_eq] at hdist
      have habs := abs_sub_le (L d) (L (iteratedDeriv m (F i) (t : ℂ))) 0
      simp only [sub_zero] at habs
      linarith only [hdist,habs,show 3*c = |L d| by dsimp [c]; ring]
  have hsub (i : ι) (ε : ℝ) :
      {t ∈ Ioo a b | ‖F i (t : ℂ)‖ ≤ ε} ⊆ {t ∈ Ioo a b | |g i t| ≤ ε} :=
    fun t ht => ⟨ht.1,(hL (F i (t : ℂ))).trans ht.2⟩
  by_cases hm : m = 0
  · refine ⟨a,b,1,1,c,hab,zero_lt_one,zero_lt_one,hc,hcert.mono ?_⟩
    intro i hi ε hε
    have hbound := volume_sublevel_le_of_iteratedDeriv_lower_bound_radius m (g i)
      (show 0 < (1 : ℝ) from zero_lt_one) hε.1.le (by simpa only [hm,pow_zero,one_mul] using hε.2)
      (fun k _ => (hi.1 k).continuousOn) (fun k _ => hi.1 k) hi.2
    have hzero : volume {t ∈ Ioo a b | |g i t| ≤ ε} ≤ 0 := by simpa only [hm,pow_zero,
      Nat.sub_self,Nat.cast_zero,zero_mul,ENNReal.ofReal_zero] using hbound
    exact (measure_mono (hsub i ε)).trans (hzero.trans bot_le)
  · let γ := (m : ℝ)⁻¹
    let B := 4 * ((2^m-1 : ℕ) : ℝ)
    let C := 1 + B * (2/c)^γ
    have hγ : 0 < γ := inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hm)
    have hC : 0 < C := by dsimp [C,B]; positivity
    refine ⟨a,b,C,γ,c,hab,hC,hγ,hc,hcert.mono ?_⟩
    intro i hi ε hε
    have hreal := volume_sublevel_le_of_iteratedDeriv_lower_bound (Nat.pos_of_ne_zero hm) (g i)
      hc hε.1 (fun k _ => (hi.1 k).continuousOn) (fun k _ => hi.1 k) hi.2
    refine (measure_mono (hsub i ε)).trans (hreal.trans (ENNReal.ofReal_le_ofReal ?_))
    change B * (2*ε/c)^γ ≤ C * ε^γ
    rw [show 2*ε/c = (2/c)*ε by ring,Real.mul_rpow (by positivity) hε.1.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg hε.1.le γ)

/-- A finite cover of a compact real set gives one power bound for the
whole set whenever the limiting holomorphic germ is nonzero at each point. -/
theorem eventually_compact_holomorphic_sublevel_bound {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (J : Set ℝ) (hJ : IsCompact J)
    (hU : IsOpen U) (hJU : ∀ s ∈ J, (s : ℂ) ∈ U)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (hconv : TendstoLocallyUniformlyOn F f l U)
    (hne : ∀ s ∈ J, ¬ ∀ᶠ z in 𝓝 (s : ℂ), f z = 0) :
    ∃ C γ δ : ℝ, 0 < C ∧ 0 < γ ∧ 0 < δ ∧
      ∀ᶠ i in l, ∀ ε ∈ Ioo 0 δ,
        volume {t ∈ J | ‖F i (t : ℂ)‖ ≤ ε} ≤ ENNReal.ofReal (C * ε^γ) := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · refine ⟨1,1,1,zero_lt_one,zero_lt_one,zero_lt_one,Eventually.of_forall fun i ε hε => ?_⟩
    simp
  choose a b C γ δ hself hC hγ hδ hbound using fun s : J =>
    eventually_local_holomorphic_sublevel_bound hU (hJU s s.2) hF hconv (hne s s.2)
  obtain ⟨P,hP⟩ := hJ.elim_finite_subcover (fun s : J => Ioo (a s) (b s))
    (fun _ => isOpen_Ioo) (fun s hs => mem_iUnion.mpr ⟨⟨s,hs⟩,hself ⟨s,hs⟩⟩)
  obtain ⟨s,hs⟩ := hJne
  obtain ⟨p,hp,_⟩ := mem_iUnion₂.mp (hP hs)
  obtain ⟨pγ,_,hγmin⟩ := P.exists_min_image γ ⟨p,hp⟩
  obtain ⟨pδ,_,hδmin⟩ := P.exists_min_image δ ⟨p,hp⟩
  have hsum : 0 ≤ ∑ p ∈ P, C p := Finset.sum_nonneg fun p _ => (hC p).le
  refine ⟨1 + ∑ p ∈ P, C p,γ pγ,min 1 (δ pδ),add_pos_of_pos_of_nonneg zero_lt_one hsum,
    hγ pγ,lt_min zero_lt_one (hδ pδ),?_⟩
  filter_upwards [(eventually_all_finset P).mpr fun p _ => hbound p] with i hi
  intro ε hε
  let V (p : J) := {t ∈ Ioo (a p) (b p) | ‖F i (t : ℂ)‖ ≤ ε}
  have hsV : {t ∈ J | ‖F i (t : ℂ)‖ ≤ ε} ⊆ ⋃ p ∈ P, V p := by
    rintro t ⟨ht,hval⟩
    obtain ⟨p,hp,hint⟩ := mem_iUnion₂.mp (hP ht)
    exact mem_iUnion₂.mpr ⟨p,hp,hint,hval⟩
  have hε₁ : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  calc
    _ ≤ volume (⋃ p ∈ P, V p) := measure_mono hsV
    _ ≤ ∑ p ∈ P, volume (V p) := measure_biUnion_finset_le P V
    _ ≤ ∑ p ∈ P, ENNReal.ofReal (C p * ε^(γ pγ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hεp : ε < δ p := hε.2.trans_le ((min_le_right _ _).trans (hδmin p hp))
      exact (hi p hp ε ⟨hε.1,hεp⟩).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε.1 hε₁ (hγmin p hp)) (hC p).le))
    _ = ENNReal.ofReal ((∑ p ∈ P, C p) * ε^(γ pγ)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (hC p).le (Real.rpow_nonneg hε.1.le _)),
        Finset.sum_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hε.1.le _))

end PeriodicAcoustic
