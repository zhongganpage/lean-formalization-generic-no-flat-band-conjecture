import PeriodicAcoustic.UniformCollisionCounting
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv

/-! A nonzero limiting holomorphic germ controls the number of real zeros
of locally uniformly converging collision resultants. -/

noncomputable section

open Set Filter
open scoped ENat Topology

namespace PeriodicAcoustic

private theorem differentiableOn_iteratedDeriv_of_isOpen {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n f) U := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (ih.analyticOnNhd hU).deriv.differentiableOn

/-- Every complex derivative also converges locally uniformly. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (h : TendstoLocallyUniformlyOn F f l U) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv n (F i)) (iteratedDeriv n f) l U := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    simpa only [iteratedDeriv_succ, Function.comp_def] using
      ih.deriv (hF.mono fun _ hi => differentiableOn_iteratedDeriv_of_isOpen hU hi n) hU

private theorem iteratedDeriv_realRestriction {f : ℂ → ℂ} {U : Set ℂ}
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
    have hd := (differentiableOn_iteratedDeriv_of_isOpen hU hf n).hasDerivAt (hU.mem_nhds ht)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, heq.deriv_eq]
    exact (L.hasFDerivAt.comp_hasDerivAt t hd.comp_ofReal).deriv

private theorem exists_real_component {z : ℂ} (hz : z ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℝ, L z ≠ 0 ∧ ∀ v w, dist (L v) (L w) ≤ dist v w := by
  by_cases hr : z.re = 0
  · refine ⟨Complex.imCLM, fun hi => hz (Complex.ext hr hi), fun v w => ?_⟩
    simpa [Real.dist_eq, dist_eq_norm, Complex.sub_im] using Complex.abs_im_le_norm (v - w)
  · refine ⟨Complex.reCLM, hr, fun v w => ?_⟩
    simpa [Real.dist_eq, dist_eq_norm, Complex.sub_re] using Complex.abs_re_le_norm (v - w)

/-- A real component of the holomorphic family detects all real zeros.
If the limiting germ is nonzero, some derivative of this component stays
nonzero throughout a fixed interval for all sufficiently late members. -/
theorem exists_real_zero_certificate_of_tendstoLocallyUniformlyOn
    {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    {U : Set ℂ} {s : ℝ} (hU : IsOpen U) (hs : (s : ℂ) ∈ U)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (h : TendstoLocallyUniformlyOn F f l U)
    (hne : ¬ ∀ᶠ z in 𝓝 (s : ℂ), f z = 0) :
    ∃ (a b : ℝ) (m : ℕ) (g : ι → ℝ → ℝ), s ∈ Ioo a b ∧
      (∀ i (t : ℝ), F i (t : ℂ) = 0 → g i t = 0) ∧
      ∀ᶠ i in l, (∀ n < m, ContinuousOn (iteratedDeriv n (g i)) (Ioo a b)) ∧
        ∀ t ∈ Ioo a b, iteratedDeriv m (g i) t ≠ 0 := by
  have hf := h.differentiableOn hF hU
  have ha := hf.analyticOnNhd hU _ hs
  have hord : analyticOrderAt f (s : ℂ) ≠ ⊤ :=
    fun htop => hne (analyticOrderAt_eq_top.mp htop)
  let m := analyticOrderNatAt f (s : ℂ)
  have hm : iteratedDeriv m f (s : ℂ) ≠ 0 :=
    ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha).mp
      (Nat.cast_analyticOrderNatAt hord).symm).2
  obtain ⟨L, hLne, hL⟩ := exists_real_component hm
  let c := |L (iteratedDeriv m f (s : ℂ))| / 2
  have hc : 0 < c := half_pos (abs_pos.mpr hLne)
  have hcont := (differentiableOn_iteratedDeriv_of_isOpen hU hf m).continuousOn.continuousAt
    (hU.mem_nhds hs)
  have hnear : ∀ᶠ t : ℝ in 𝓝 s, (t : ℂ) ∈ U ∧
      dist (iteratedDeriv m f (t : ℂ)) (iteratedDeriv m f (s : ℂ)) < c := by
    have h₁ : ∀ᶠ t : ℝ in 𝓝 s, (t : ℂ) ∈ U :=
      (hU.preimage Complex.continuous_ofReal).mem_nhds hs
    have h₂ := (hcont.comp Complex.continuous_ofReal.continuousAt).tendsto.eventually
      (Metric.ball_mem_nhds (iteratedDeriv m f (s : ℂ)) hc)
    exact h₁.and h₂
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let a := s - r / 2
  let b := s + r / 2
  have hsub : Icc a b ⊆ Metric.ball s r := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [a, b] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgood (t : ℝ) (ht : t ∈ Icc a b) := hball (hsub ht)
  let K := Complex.ofReal '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKU : K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hgood t ht).1
  have hclose := Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp
      (tendstoLocallyUniformlyOn_iteratedDeriv hU hF h m) K hKU hK) c hc
  let g (i : ι) (t : ℝ) := L (F i (t : ℂ))
  refine ⟨a, b, m, g, ⟨sub_lt_self _ (half_pos hr), lt_add_of_pos_right _ (half_pos hr)⟩,
    fun i t ht => by simp [g, ht], ?_⟩
  filter_upwards [hF, hclose] with i hi hiClose
  constructor
  · intro n _ t ht
    have htU := (hgood t (Ioo_subset_Icc_self ht)).1
    have hnear' : ∀ᶠ x : ℝ in 𝓝 t, (x : ℂ) ∈ U :=
      (hU.preimage Complex.continuous_ofReal).mem_nhds htU
    have heq : iteratedDeriv n (g i) =ᶠ[𝓝 t] (L ∘ iteratedDeriv n (F i) ∘ Complex.ofReal) :=
      hnear'.mono fun _ hx => iteratedDeriv_realRestriction hU hi L n hx
    have hcont' := (differentiableOn_iteratedDeriv_of_isOpen hU hi n).continuousOn.continuousAt
      (hU.mem_nhds htU)
    exact ((L.continuous.continuousAt.comp
      (hcont'.comp Complex.continuous_ofReal.continuousAt)).congr heq.symm).continuousWithinAt
  · intro t ht
    have htc := Ioo_subset_Icc_self ht
    have hg := hgood t htc
    change iteratedDeriv m (fun x : ℝ => L (F i (x : ℂ))) t ≠ 0
    rw [iteratedDeriv_realRestriction hU hi L m hg.1]
    intro hz
    have hfirst := (hL _ _).trans_lt (hiClose (t : ℂ) ⟨t, htc, rfl⟩)
    have hsecond := (hL _ _).trans_lt hg.2
    have hdist := (dist_triangle (L (iteratedDeriv m f (s : ℂ)))
      (L (iteratedDeriv m f (t : ℂ))) (L (iteratedDeriv m (F i) (t : ℂ)))).trans_lt
      (add_lt_add (by simpa only [dist_comm] using hsecond) hfirst)
    rw [hz, Real.dist_eq, sub_zero] at hdist
    linarith only [hdist, show c = |L (iteratedDeriv m f (s : ℂ))| / 2 from rfl]

/-- Near a real point where the limiting holomorphic germ is nonzero,
all sufficiently late members have a common finite bound on the number
of distinct real zeros in a fixed interval. -/
theorem eventually_encard_real_zeros_le_of_tendstoLocallyUniformlyOn
    {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    {U : Set ℂ} {s : ℝ} (hU : IsOpen U) (hs : (s : ℂ) ∈ U)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U)
    (h : TendstoLocallyUniformlyOn F f l U)
    (hne : ¬ ∀ᶠ z in 𝓝 (s : ℂ), f z = 0) :
    ∃ (a b : ℝ) (m : ℕ), s ∈ Ioo a b ∧
      ∀ᶠ i in l, {t ∈ Ioo a b | F i (t : ℂ) = 0}.encard ≤ m := by
  obtain ⟨a, b, m, g, hsab, hg, hcert⟩ :=
    exists_real_zero_certificate_of_tendstoLocallyUniformlyOn hU hs hF h hne
  refine ⟨a, b, m, hsab, hcert.mono fun i hi => ?_⟩
  have hsub : {t ∈ Ioo a b | F i (t : ℂ) = 0} ⊆ {t ∈ Ioo a b | g i t = 0} :=
    fun t ht => ⟨ht.1, hg i t ht.2⟩
  exact (encard_mono hsub).trans
    (encard_zeros_Ioo_le_of_iteratedDeriv_ne_zero a b m (g i) hi.1 hi.2)

/-- A compact relation has uniformly bounded parameter projections if
each collision has a local holomorphic detector that varies locally
uniformly with the underlying data and has a nonzero germ at the centre. -/
theorem uniform_collision_projection_encard_le_of_holomorphic {X : Type*} [TopologicalSpace X]
    (S : Set (X × (ℝ × ℝ))) (hS : IsCompact S)
    (hlocal : ∀ p ∈ S, ∃ (U : Set ℂ) (D : X → ℂ → ℂ),
      IsOpen U ∧ (p.2.1 : ℂ) ∈ U ∧
      (∀ᶠ x in 𝓝 p.1, DifferentiableOn ℂ (D x) U) ∧
      TendstoLocallyUniformlyOn D (D p.1) (𝓝 p.1) U ∧
      (¬ ∀ᶠ z in 𝓝 (p.2.1 : ℂ), D p.1 z = 0) ∧
      ∀ᶠ q : X × (ℝ × ℝ) in 𝓝 p, q ∈ S → D q.1 (q.2.1 : ℂ) = 0) :
    ∃ N : ℕ, ∀ x, {s | ∃ E, (x,s,E) ∈ S}.encard ≤ N := by
  apply uniform_collision_projection_encard_le S hS
  intro p hp
  obtain ⟨U, D, hU, hs, hD, hconv, hne, hzero⟩ := hlocal p hp
  obtain ⟨a, b, m, g, hab, hg, hcert⟩ :=
    exists_real_zero_certificate_of_tendstoLocallyUniformlyOn hU hs hD hconv hne
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.mp hzero
  obtain ⟨I, hI, W, hW, hIW⟩ := mem_nhds_prod_iff.mp hQ
  obtain ⟨A, hA, hAo, hpA⟩ := mem_nhds_iff.mp (inter_mem hP hcert)
  obtain ⟨a', b', hpab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hI (Ioo_mem_nhds hab.1 hab.2))
  obtain ⟨B, hB, hBo, hpB⟩ := mem_nhds_iff.mp hW
  refine ⟨A, a', b', B, m, g, hAo, hBo, hpA, hpab, hpB, ?_, ?_, ?_⟩
  · exact fun x hx n hn => ((hA hx).2.1 n hn).mono fun _ ht => (hsub ht).2
  · exact fun x hx t ht => (hA hx).2.2 t (hsub ht).2
  · intro x hx t ht E hE he
    exact hg x t (hPQ ⟨(hA hx).1, hIW ⟨(hsub ht).1, hB hE⟩⟩ he)

end PeriodicAcoustic
