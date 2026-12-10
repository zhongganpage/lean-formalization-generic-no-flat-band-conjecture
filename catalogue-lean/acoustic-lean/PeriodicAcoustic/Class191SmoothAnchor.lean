import PeriodicAcoustic.Class191FixedFourierPanel
import PeriodicAcoustic.Class191MomentKernelDensity

/-! Transfer a separated smooth endpoint to a real Fourier direction
while preserving every prescribed moment exactly. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic.Class191

theorem exists_moment_fourier_anchor_of_smooth {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (profile : X →ₗ[ℝ] (Cell → ℝ)) (moments : X →L[ℝ] Y)
    (D : Submodule ℝ X) (hD : Dense (D : Set X))
    (hDF : ∀ h ∈ D, Class31.FiniteRealFourier (profile h))
    (A : X → Field) (hA : ∀ b, BoundedField (A b))
    (hc : ∀ i j, Continuous fun b => fieldEntryCLM (A b) (hA b) i j)
    (b h₀ : X) {ε a : ℝ} (hε : ‖h₀‖ < ε) (hM : moments h₀ = 0)
    (ha : 0 < a) (hell : RealElliptic (A (b+h₀)) a)
    {I : Set ℝ} (hI : IsCompact I) (k l : Phase)
    (hEnd : ∀ E ∈ I, ¬ (Present (A (b+h₀)) k E ∧ Present (A (b+h₀)) l E)) :
    ∃ h, ‖h‖ < ε ∧ Class31.FiniteRealFourier (profile h) ∧ moments h = 0 ∧
      ∀ E ∈ I, ¬ (Present (A (b+h)) k E ∧ Present (A (b+h)) l E) := by
  have hSep := eventually_two_phase_separation_on_compact (fun y => A (b+y))
    (fun y => hA (b+y)) (fun i j => (hc i j).comp (continuous_const.add continuous_id))
    h₀ ha hell hI k l hEnd
  have hNear : ∀ᶠ h in 𝓝 h₀, ‖h‖ < ε := (isOpen_lt continuous_norm continuous_const).mem_nhds hε
  have hFreq := mem_closure_iff_frequently.mp (mem_closure_moment_kernel D hD moments hM)
  obtain ⟨h,⟨hhD,hhM⟩,hh,hs⟩ := (hFreq.and_eventually (hNear.and hSep)).exists
  exact ⟨h,hh,hDF h hhD,hhM,hs⟩

/-- A compact family needs only smooth bounded-window separated endpoints.
The dense trial subspace supplies real Fourier approximants in the same
coefficient norm, including the prescribed directional derivative. -/
theorem exists_uniform_moment_fourier_panel_of_smooth_anchors {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (profile : X →ₗ[ℝ] (Cell → ℝ)) (moments : X →L[ℝ] Y)
    (D : Submodule ℝ X) (hD : Dense (D : Set X))
    (hDF : ∀ h ∈ D, Class31.FiniteRealFourier (profile h))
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
    (hPoint : ∀ b ∈ K, ∀ ε > 0, ∃ h, ‖h‖ < ε ∧ moments h = 0 ∧ (b+h) ∈ U ∧
      ∀ E ∈ Icc 0 (E₀*Real.exp C),
        ¬ (Present (A (b+h)) k E ∧ Present (A (b+h)) l E)) :
    ∃ (N : ℕ) (F : Finset X),
      (∀ h ∈ F, fourierDegreeAtMost N (profile h) ∧ moments h = 0) ∧
      ∀ b ∈ K, ∃ h ∈ F,
        (∀ s ∈ Icc (0 : ℝ) 1, b+s • h ∈ U) ∧
        {s ∈ Icc (0 : ℝ) 1 | ¬ NoFlatOn (A (b+s • h)) univ}.Finite := by
  apply exists_uniform_moment_fourier_panel profile moments.toLinearMap A hA hc m v k l
    hAff hB hSym hK hU hKU ha hEll hC hTail
  intro b hb ε hε
  obtain ⟨h,hh,hM,hU',hSep⟩ := hPoint b hb ε hε
  exact exists_moment_fourier_anchor_of_smooth profile moments D hD hDF A hA hc b h hh hM
    ha (hEll _ hU') isCompact_Icc k l hSep

end PeriodicAcoustic.Class191
