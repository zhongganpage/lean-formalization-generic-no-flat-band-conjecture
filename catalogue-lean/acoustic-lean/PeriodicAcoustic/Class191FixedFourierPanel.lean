import PeriodicAcoustic.Class191BoundedTerminalGap
import PeriodicAcoustic.Class31OpticalFourier
import PeriodicAcoustic.LowModeMass

/-! A compact coefficient family has a fixed finite real Fourier panel
once each base has a moment-preserving bounded-window anchor. -/

noncomputable section

open Set Filter UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class191

def fourierDegreeAtMost (N : ℕ) (f : Cell → ℝ) : Prop :=
  ∃ L : List (Index × ℂ), (∀ a ∈ L, a.1 ∈ modeCube N) ∧
    ∀ x, (f x : ℂ) = (L.map (fun a => a.2 * mFourier a.1 x)).sum

private theorem fourierDegreeAtMost_mono {f : Cell → ℝ} {M N : ℕ} (hMN : M ≤ N)
    (hf : fourierDegreeAtMost M f) : fourierDegreeAtMost N f := by
  obtain ⟨L,hL,hf⟩ := hf
  refine ⟨L,fun a ha => ?_,hf⟩
  simpa only [modeCube,Fintype.mem_piFinset,Finset.mem_Icc] using
    (show ∀ i, -(N : ℤ) ≤ a.1 i ∧ a.1 i ≤ N from fun i => by
      have hMi : -(M : ℤ) ≤ a.1 i ∧ a.1 i ≤ M := by
        have hh := hL a ha
        simp only [modeCube,Fintype.mem_piFinset,Finset.mem_Icc] at hh
        exact hh i
      have hZ : (M : ℤ) ≤ N := by exact_mod_cast hMN
      exact ⟨(neg_le_neg hZ).trans hMi.1,hMi.2.trans hZ⟩)

theorem exists_fourierDegreeAtMost {f : Cell → ℝ} (hf : Class31.FiniteRealFourier f) :
    ∃ N, fourierDegreeAtMost N f := by
  obtain ⟨L,hL⟩ := hf
  let N := (L.toFinset).sup fun a => Finset.univ.sup fun i : Fin 3 => (a.1 i).natAbs
  refine ⟨N,L,fun a ha => ?_,hL⟩
  simp only [modeCube,Fintype.mem_piFinset,Finset.mem_Icc]
  intro i
  have hn : (a.1 i).natAbs ≤ N :=
    (Finset.le_sup (f := fun i : Fin 3 => (a.1 i).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun a : Index × ℂ => Finset.univ.sup fun i : Fin 3 => (a.1 i).natAbs)
        (List.mem_toFinset.mpr ha))
  have hZ : |a.1 i| ≤ (N : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hn
  exact abs_le.mp hZ

def rankOneDirection (m : Cell → ℝ) (v : Phase) (h : Cell → ℝ) : Field :=
  fun x i j => m x * h x * v i * v j

/-- Absence of a common energy at two fixed phases is open on a compact
energy interval in a norm-continuous coefficient family. -/
theorem eventually_two_phase_separation_on_compact {X : Type*} [TopologicalSpace X]
    (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hc : ∀ i j, Continuous fun x => fieldEntryCLM (A x) (hA x) i j)
    (x : X) {a : ℝ} (ha : 0 < a) (hell : RealElliptic (A x) a)
    {I : Set ℝ} (hI : IsCompact I) (k l : Phase)
    (hsep : ∀ E ∈ I, ¬ (Present (A x) k E ∧ Present (A x) l E)) :
    ∀ᶠ y in 𝓝 x, ∀ E ∈ I, ¬ (Present (A y) k E ∧ Present (A y) l E) := by
  classical
  apply hI.eventually_forall_of_forall_eventually
  intro E hE
  have hLocal (j : Phase) (hj : ¬ Present (A x) j E) :
      ∀ᶠ p : X × ℝ in 𝓝 (x,E), ¬ Present (A p.1) j p.2 := by
    have hu := (isUnit_formPencil_iff_omitted (A x) (hA x) a ha hell E j).mpr hj
    let P := fun p : X × ℝ => formPencil (A p.1) (hA p.1) p.2 j
    have hopen : IsOpen (P ⁻¹' {T | IsUnit T}) := (Units.isOpen (R := formGraph 0 →L[ℂ] formGraph 0)).preimage
      (continuous_parametric_formPencil A hA hc j)
    have hev : ∀ᶠ p : X × ℝ in 𝓝 (x,E), IsUnit (formPencil (A p.1) (hA p.1) p.2 j) :=
      hopen.mem_nhds (show (x,E) ∈ P ⁻¹' {T | IsUnit T} from hu)
    filter_upwards [hev] with p hp
    intro h
    obtain ⟨u,hu',hz⟩ := (present_iff_formPencil_kernel (A p.1) (hA p.1) p.2 j).mp h
    exact hu' ((ContinuousLinearMap.isUnit_iff_bijective.mp hp).1
      (hz.trans ((formPencil (A p.1) (hA p.1) p.2 j).map_zero.symm)))
  by_cases hk : Present (A x) k E
  · have hl : ¬ Present (A x) l E := fun hl => hsep E hE ⟨hk,hl⟩
    exact (hLocal l hl).mono (fun _ h h' => h h'.2)
  · exact (hLocal k hk).mono (fun _ h h' => h h'.1)

/-- One finite masked Fourier panel works on the entire compact family.
The bounded-window anchor is the local splitting input. Its energies
are checked at a common endpoint window large enough for continuation. -/
theorem exists_uniform_moment_fourier_panel {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (profile : X →ₗ[ℝ] (Cell → ℝ)) (moments : X →ₗ[ℝ] Y)
    (A : X → Field) (hA : ∀ b, BoundedField (A b))
    (hc : ∀ i j, Continuous fun b => fieldEntryCLM (A b) (hA b) i j)
    (m : Cell → ℝ) (v k l : Phase)
    (hAff : ∀ b h s, A (b+s • h) = affineField (A b) (rankOneDirection m v (profile h)) s)
    (hB : ∀ h, BoundedField (rankOneDirection m v (profile h)))
    (hSym : ∀ b x i j, A b x i j = A b x j i)
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {a C E₀ : ℝ} (ha : 0 < a) (hEll : ∀ b ∈ U, RealElliptic (A b) a)
    (hC : ∀ h, ‖h‖ < 1 → 4 * tensorNormSum _ (hB h)/a ≤ C)
    (hTail : ∀ b ∈ U, NoFlatOn (A b) (Ioi E₀))
    (hPoint : ∀ b ∈ K, ∀ ε > 0, ∃ h, ‖h‖ < ε ∧
      Class31.FiniteRealFourier (profile h) ∧ moments h = 0 ∧
      ∀ E ∈ Icc 0 (E₀*Real.exp C),
        ¬ (Present (A (b+h)) k E ∧ Present (A (b+h)) l E)) :
    ∃ (N : ℕ) (F : Finset X),
      (∀ h ∈ F, fourierDegreeAtMost N (profile h) ∧ moments h = 0) ∧
      ∀ b ∈ K, ∃ h ∈ F,
        (∀ s ∈ Icc (0 : ℝ) 1, b+s • h ∈ U) ∧
        {s ∈ Icc (0 : ℝ) 1 | ¬ NoFlatOn (A (b+s • h)) univ}.Finite := by
  classical
  let J := Icc (-1 : ℝ) 2
  have hIn (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : J ∈ 𝓝 s := by
    exact Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  have hLocal (b : K) : ∃ h : X, ‖h‖ < 1 ∧ Class31.FiniteRealFourier (profile h) ∧
      moments h = 0 ∧ ∀ᶠ y in 𝓝 b.1,
        (∀ s ∈ J, y+s • h ∈ U) ∧
        ∀ E ∈ Icc 0 (E₀*Real.exp C), ¬ (Present (A (y+h)) k E ∧ Present (A (y+h)) l E) := by
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU b.1 (hKU b.2)
    obtain ⟨h,hh,hF,hM,hGap⟩ := hPoint b.1 b.2 (min 1 (r/3)) (lt_min zero_lt_one (by positivity))
    have hn : ‖h‖ < 1 := hh.trans_le (min_le_left _ _)
    have hnr : ‖h‖ < r/3 := hh.trans_le (min_le_right _ _)
    have hPath (s : ℝ) (hs : s ∈ J) : b.1+s • h ∈ U := by
      apply hball
      rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      have hsa : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1],hs.2⟩
      exact (mul_le_mul_of_nonneg_right hsa (norm_nonneg h)).trans_lt (by linarith)
    refine ⟨h,hn,hF,hM,?_⟩
    have hJev : ∀ᶠ y in 𝓝 b.1, ∀ s ∈ J, y+s • h ∈ U := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro s hs
      exact ((continuous_fst.add (continuous_snd.smul continuous_const)).continuousAt.tendsto)
        (hU.mem_nhds (hPath s hs))
    have hEq1 : b.1+(1:ℝ) • h = b.1+h := by rw [one_smul]
    exact hJev.and (eventually_two_phase_separation_on_compact (fun y => A (y+h))
      (fun y => hA (y+h)) (fun i j => (hc i j).comp (continuous_id.add continuous_const))
      b.1 ha (hEll _ (hEq1 ▸ hPath 1 (by norm_num [J]))) isCompact_Icc k l hGap)
  choose H hH hHF hHM hEv using hLocal
  choose W hW hWO hWb using fun b => eventually_nhds_iff.mp (hEv b)
  obtain ⟨P,hP⟩ := hK.elim_finite_subcover W hWO (fun b hb => mem_iUnion.mpr ⟨⟨b,hb⟩,hWb ⟨b,hb⟩⟩)
  let degree (b : K) := Nat.find (exists_fourierDegreeAtMost (hHF b))
  let N := P.sup degree
  let F := P.image H
  refine ⟨N,F,?_ ,?_⟩
  · intro h hh
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hh
    exact ⟨fourierDegreeAtMost_mono (Finset.le_sup hb) (Nat.find_spec (exists_fourierDegreeAtMost (hHF b))),hHM b⟩
  · intro b hb
    obtain ⟨q,hq,hbq⟩ := mem_iUnion₂.mp (hP hb)
    let h := H q
    have hp := (hW q b hbq).1
    have hg := (hW q b hbq).2
    have hp' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : b+s • h ∈ U :=
      hp s (mem_of_mem_nhds (hIn s hs))
    refine ⟨h,Finset.mem_image.mpr ⟨q,hq,rfl⟩,hp',?_⟩
    let B := rankOneDirection m v (profile h)
    have hEnd : affineField (A b) B 1 = A (b+h) := by
      simpa only [one_smul,B] using (hAff b h 1).symm
    have hFinite := finite_two_phase_collisions_of_bounded_terminal_gap (A b) B (hA b) (hB h) k l
      isClosed_Icc hIn (fun s => hAff b h s ▸ hSym (b+s • h)) ha
      (fun s hs => hAff b h s ▸ hEll _ (hp s hs)) (hC h (hH q))
      (E₀ := E₀) (by simpa only [hEnd] using hg)
    apply hFinite.subset
    rintro s ⟨hs,hBad⟩
    have hFlat : ∃ E, Flat (A (b+s • h)) E := by
      simpa only [NoFlatOn,mem_univ,true_implies,not_forall,not_exists,not_not,Flat] using hBad
    obtain ⟨E,hf⟩ := hFlat
    have hE₀ := present_nonneg ha.le (hA _) (hEll _ (hp' s hs)) (hf k)
    have hE₁ : E ≤ E₀ := by
      by_contra! ht
      obtain ⟨p,hp'⟩ := hTail _ (hp' s hs) E ht
      exact hp' (hf p)
    refine ⟨hs,E,⟨hE₀,hE₁⟩,?_⟩
    rw [← hAff b h s]
    exact ⟨hf k,hf l⟩

end PeriodicAcoustic.Class191
