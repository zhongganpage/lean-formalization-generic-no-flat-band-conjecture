import FlatBands.RellichFactor
import Mathlib.Analysis.InnerProductSpace.Spectrum

open Filter Set
open scoped Topology

namespace FlatBands

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real eigenvalues of a bounded complex Hilbert-space endomorphism. -/
def IsRealEigenvalue (T : H →L[ℂ] H) (E : ℝ) : Prop :=
  ∃ v : H, v ≠ 0 ∧ T v = E • v

/-- A finite analytic spectral description at one real parameter. Each branch
has a local unit eigenvector, and the list covers all real eigenvalues. -/
def HasRellichGerm (A : ℝ → H →L[ℂ] H) (a : ℝ) : Prop :=
  ∃ fs : List (ℝ → ℝ),
    (∀ f ∈ fs, AnalyticAt ℝ f a ∧ ∃ v : ℝ → H, AnalyticAt ℝ v a ∧
      ∀ᶠ t in 𝓝 a, ‖v t‖ = 1 ∧ A t (v t) = f t • v t) ∧
    ∀ᶠ t in 𝓝 a, ∀ E : ℝ, IsRealEigenvalue (A t) E → ∃ f ∈ fs, E = f t

section Compression

variable {K L : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- A coordinate map from a fixed Hilbert space to a moving invariant subspace. -/
def IsAnalyticCompression (A : ℝ → H →L[ℂ] H) (S : ℝ → K →L[ℂ] K)
    (J : ℝ → K →L[ℂ] H) (a : ℝ) : Prop :=
  AnalyticAt ℝ J a ∧ ∀ᶠ t in 𝓝 a, ∀ v : K, ‖J t v‖ = ‖v‖ ∧ A t (J t v) = J t (S t v)

theorem IsAnalyticCompression.lift_eigenvector {A : ℝ → H →L[ℂ] H} {S : ℝ → K →L[ℂ] K}
    {J : ℝ → K →L[ℂ] H} {a : ℝ} (h : IsAnalyticCompression A S J a)
    {f : ℝ → ℝ} {v : ℝ → K} (hv : AnalyticAt ℝ v a)
    (he : ∀ᶠ t in 𝓝 a, ‖v t‖ = 1 ∧ S t (v t) = f t • v t) :
    AnalyticAt ℝ (fun t => J t (v t)) a ∧
      ∀ᶠ t in 𝓝 a, ‖J t (v t)‖ = 1 ∧ A t (J t (v t)) = f t • J t (v t) := by
  refine ⟨?_, ?_⟩
  · let ev : K →L[ℝ] (K →L[ℂ] H) →L[ℝ] H :=
      (ContinuousLinearMap.apply ℂ H).bilinearRestrictScalars ℝ
    exact (ev.analyticAt_bilinear (v a, J a)).comp₂ hv h.1
  · filter_upwards [h.2, he] with t ht hvt
    refine ⟨(ht (v t)).1.trans hvt.1, ?_⟩
    rw [(ht (v t)).2, hvt.2]
    exact (J t).map_smul (f t : ℂ) (v t)

/-- A pair of compressions that jointly contain the spectrum can be labeled by
combining the two finite analytic label families. -/
theorem HasRellichGerm.of_two_compressions
    {A : ℝ → H →L[ℂ] H} {S : ℝ → K →L[ℂ] K} {T : ℝ → L →L[ℂ] L}
    {J : ℝ → K →L[ℂ] H} {J' : ℝ → L →L[ℂ] H} {a : ℝ}
    (hS : HasRellichGerm S a) (hT : HasRellichGerm T a)
    (hJ : IsAnalyticCompression A S J a) (hJ' : IsAnalyticCompression A T J' a)
    (hC : ∀ᶠ t in 𝓝 a, ∀ E, IsRealEigenvalue (A t) E →
      IsRealEigenvalue (S t) E ∨ IsRealEigenvalue (T t) E) : HasRellichGerm A a := by
  obtain ⟨fs, hfs, hSf⟩ := hS
  obtain ⟨gs, hgs, hTg⟩ := hT
  refine ⟨fs ++ gs, ?_, ?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨hfa, v, hv, he⟩ := hfs f hf
      exact ⟨hfa, fun t => J t (v t), hJ.lift_eigenvector hv he⟩
    · obtain ⟨hfa, v, hv, he⟩ := hgs f hf
      exact ⟨hfa, fun t => J' t (v t), hJ'.lift_eigenvector hv he⟩
  · filter_upwards [hC, hSf, hTg] with t ht hs hg E hE
    rcases ht E hE with hE | hE
    · obtain ⟨f, hf, he⟩ := hs E hE
      exact ⟨f, List.mem_append_left _ hf, he⟩
    · obtain ⟨f, hf, he⟩ := hg E hE
      exact ⟨f, List.mem_append_right _ hf, he⟩

/-- Transfer an eigenvalue through isometric coordinates on an invariant range. -/
theorem isRealEigenvalue_of_mem_compression_range
    {A : H →L[ℂ] H} {S : K →L[ℂ] K} {J : K →L[ℂ] H}
    (hJ : ∀ v, ‖J v‖ = ‖v‖ ∧ A (J v) = J (S v))
    {E : ℝ} {v : H} (hne : v ≠ 0) (hv : A v = E • v) (hmem : v ∈ J.range) :
    IsRealEigenvalue S E := by
  obtain ⟨w, rfl⟩ := hmem
  have hinj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hx₀ : J x = 0 := LinearMap.mem_ker.mp hx
    have hx' : ‖J x‖ = 0 := by rw [hx₀, norm_zero]
    exact norm_eq_zero.mp ((hJ x).1.symm.trans hx')
  refine ⟨w, fun hw => hne (by simp [hw]), hinj ?_⟩
  change A (J w) = E • J w at hv
  rw [← (hJ w).2, hv]
  exact (J.map_smul (E : ℂ) w).symm

/-- Complementary invariant ranges jointly cover the eigenvalues. -/
theorem eigenvalues_in_one_of_complementary_ranges {A P : H →L[ℂ] H}
    (hP : Commute P A) {E : ℝ} (hE : IsRealEigenvalue A E) :
    (∃ v ∈ P.range, v ≠ 0 ∧ A v = E • v) ∨
      ∃ v ∈ (1 - P).range, v ≠ 0 ∧ A v = E • v := by
  obtain ⟨v, hv, he⟩ := hE
  have hPA : P (A v) = A (P v) := congrArg (fun T : H →L[ℂ] H => T v) hP.eq
  have hPv : A (P v) = E • P v := hPA.symm.trans (by rw [he]; exact P.map_smul (E : ℂ) v)
  by_cases hz : P v = 0
  · right
    refine ⟨v, ⟨v, ?_⟩, hv, he⟩
    change v - P v = v
    rw [hz, sub_zero]
  · exact Or.inl ⟨P v, ⟨v, rfl⟩, hz, hPv⟩

end Compression

private theorem exists_unit_eigenvector {A : H →L[ℂ] H} [CompleteSpace H] [FiniteDimensional ℂ H]
    [Nontrivial H] (hA : IsSelfAdjoint A) : ∃ E : ℝ, ∃ v : H, ‖v‖ = 1 ∧ A v = E • v := by
  let hS := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA)
  let d := Module.finrank ℂ H
  let i : Fin d := ⟨0, Module.finrank_pos⟩
  refine ⟨hS.eigenvalues rfl i, hS.eigenvectorBasis rfl i, (hS.eigenvectorBasis rfl).orthonormal.norm_eq_one i, ?_⟩
  exact hS.apply_eigenvectorBasis rfl i

omit [InnerProductSpace ℂ H] in
theorem IsRealEigenvalue.ne_zero_of_norm_eq_one {v : H} (h : ‖v‖ = 1) : v ≠ 0 := by
  intro hv
  simp [hv] at h

private theorem hasRellichGerm_of_eventually_scalar {A : ℝ → H →L[ℂ] H} {a : ℝ}
    (e : H) (he : ‖e‖ = 1) {c : ℝ → ℝ} (hc : AnalyticAt ℝ c a)
    (hA : A =ᶠ[𝓝 a] fun t => c t • (1 : H →L[ℂ] H)) : HasRellichGerm A a := by
  refine ⟨[c], ?_, ?_⟩
  · intro f hf
    obtain rfl := List.mem_singleton.mp hf
    refine ⟨hc, fun _ => e, analyticAt_const, ?_⟩
    filter_upwards [hA] with t ht
    exact ⟨he, by rw [ht]; rfl⟩
  · filter_upwards [hA] with t ht E hE
    obtain ⟨u, hne, hu⟩ := hE
    rw [ht] at hu
    change c t • u = E • u at hu
    exact ⟨c, List.mem_singleton_self c, smul_left_injective ℝ hne hu.symm⟩

/-- An analytic eigensystem for the first non-scalar factor gives one for the
original germ by restoring the scalar term and power. -/
theorem HasRellichGerm.of_factor {A B : ℝ → H →L[ℂ] H} {a : ℝ}
    (hB : HasRellichGerm B a) (hnonempty : ∃ E, IsRealEigenvalue (B a) E)
    {c : ℝ → ℝ} (hc : AnalyticAt ℝ c a) (m : ℕ)
    (hA : A =ᶠ[𝓝 a] fun t => c t • (1 : H →L[ℂ] H) + (t - a) ^ m • B t) :
    HasRellichGerm A a := by
  obtain ⟨fs, hf, hcover⟩ := hB
  let g (f : ℝ → ℝ) (t : ℝ) := c t + (t - a) ^ m * f t
  have hg (t : ℝ) (ht : A t = c t • (1 : H →L[ℂ] H) + (t - a) ^ m • B t) (v : H) :
      A t v = c t • v + (t - a) ^ m • B t v := by
    rw [ht]
    rfl
  refine ⟨fs.map g, ?_, ?_⟩
  · intro f hmem
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hFa, v, hv, hw⟩ := hf F hF
    refine ⟨hc.add (((analyticAt_id.sub analyticAt_const).pow m).mul hFa), v, hv, ?_⟩
    filter_upwards [hA, hw] with t ht hvt
    refine ⟨hvt.1, ?_⟩
    rw [hg t ht, hvt.2, smul_smul, ← add_smul]
  · obtain ⟨E₀, hE₀⟩ := hnonempty
    obtain ⟨f₀, hf₀, _⟩ := hcover.self_of_nhds E₀ hE₀
    filter_upwards [hA, hcover] with t ht hcov E hE
    obtain ⟨v, hne, hEv⟩ := hE
    rw [hg t ht] at hEv
    by_cases hn : (t - a) ^ m = 0
    · rw [hn, zero_smul, add_zero] at hEv
      exact ⟨g f₀, List.mem_map.mpr ⟨f₀, hf₀, rfl⟩,
        by simpa [g, hn] using smul_left_injective ℝ hne hEv.symm⟩
    · let q := (E - c t) / (t - a) ^ m
      have hev : IsRealEigenvalue (B t) q := by
        refine ⟨v, hne, ?_⟩
        apply smul_right_injective H hn
        have hh : (t - a) ^ m * q = E - c t := by
          dsimp [q]
          field_simp
        change (t - a) ^ m • B t v = (t - a) ^ m • (q • v)
        rw [smul_smul, hh, sub_smul]
        exact eq_sub_of_add_eq (by simpa only [add_comm] using hEv)
      obtain ⟨f, hfm, heq⟩ := hcov q hev
      refine ⟨g f, List.mem_map.mpr ⟨f, hfm, rfl⟩, ?_⟩
      have hmul : (E - c t) = (t - a) ^ m * f t :=
        (div_eq_iff hn).mp heq |>.trans (mul_comm _ _)
      dsimp [g]
      linarith

/-- In finite dimension it suffices to prove the dimension-reduction step
when the central operator is non-scalar. -/
theorem finiteDimensional_rellichGerm_of_nonscalar_reduction
    (step : ∀ n : ℕ,
      (∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        [FiniteDimensional ℂ K],
        ∀ (S : ℝ → K →L[ℂ] K) (b : ℝ), Module.finrank ℂ K < n →
          AnalyticAt ℝ S b → (∀ᶠ t in 𝓝 b, IsSelfAdjoint (S t)) → HasRellichGerm S b) →
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        [FiniteDimensional ℂ K], ∀ (S : ℝ → K →L[ℂ] K) (b : ℝ),
        Module.finrank ℂ K = n → AnalyticAt ℝ S b →
        (∀ᶠ t in 𝓝 b, IsSelfAdjoint (S t)) →
        (∀ x : ℝ, S b ≠ x • (1 : K →L[ℂ] K)) → HasRellichGerm S b)
    {A : ℝ → H →L[ℂ] H} {a : ℝ} [CompleteSpace H] [FiniteDimensional ℂ H]
    (hA : AnalyticAt ℝ A a) (hS : ∀ᶠ t in 𝓝 a, IsSelfAdjoint (A t)) : HasRellichGerm A a := by
  suffices ∀ n : ℕ, ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [FiniteDimensional ℂ K],
      ∀ (S : ℝ → K →L[ℂ] K) (b : ℝ), Module.finrank ℂ K = n →
        AnalyticAt ℝ S b → (∀ᶠ t in 𝓝 b, IsSelfAdjoint (S t)) → HasRellichGerm S b by
    exact this _ H A a rfl hA hS
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K _ _ _ _ S b hn hA hS
    cases subsingleton_or_nontrivial K with
    | inl hs =>
      refine ⟨[], by simp, ?_⟩
      filter_upwards with t E hE
      exact (hE.choose_spec.1 (Subsingleton.elim _ _)).elim
    | inr hs =>
      obtain ⟨_, e, he, _⟩ := exists_unit_eigenvector hS.self_of_nhds
      obtain ⟨c, hc, hscalar | ⟨m, B, hB, hBS, hBns, hfact⟩⟩ :=
        analyticAt_scalar_or_nonscalar_factor hA hS e he
      · exact hasRellichGerm_of_eventually_scalar e he hc hscalar
      · refine HasRellichGerm.of_factor (step n (fun L _ _ _ _ T b hT hTa hTs =>
          ih _ hT L T b rfl hTa hTs) K B b hn hB hBS hBns) ?_ hc m hfact
        obtain ⟨E, v, hv, heq⟩ := exists_unit_eigenvector hBS.self_of_nhds
        exact ⟨E, v, IsRealEigenvalue.ne_zero_of_norm_eq_one hv, heq⟩

end FlatBands
