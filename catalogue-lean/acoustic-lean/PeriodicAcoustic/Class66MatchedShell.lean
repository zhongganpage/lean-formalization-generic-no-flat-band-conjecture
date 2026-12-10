import PeriodicAcoustic.Class66MatchedHeight
import PeriodicAcoustic.Class60ShellComponents

/-! The anisotropic resonance shell retains its collinear component
structure for the energy-dependent matching height. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class60

private theorem stripWidth_mul_le (C : Fin 2 → Fin 2 → ℝ) (L s : ℝ) (hs : 1 ≤ s)
    (q : TransverseLattice) :
    anisotropicStripWidth C (L*s) q ≤ s*anisotropicStripWidth C L q := by
  unfold anisotropicStripWidth
  rw [mul_add,mul_comm s L]
  apply add_le_add_right
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hs (show 0 ≤ |stationaryTransverseEnergy C 0 q|/2 by positivity)

theorem anisotropicTwoStripEnergyCap_mul_le (C : Fin 2 → Fin 2 → ℝ)
    (L s : ℝ) (hL : 0 ≤ L) (hs : 1 ≤ s) (q r : TransverseLattice) :
    anisotropicTwoStripEnergyCap C (L*s) q r ≤ s^2*anisotropicTwoStripEnergyCap C L q r := by
  let a := transverseDualShift C q 0
  let b := transverseDualShift C q 1
  let c := transverseDualShift C r 0
  let d := transverseDualShift C r 1
  let K (w : ℝ) :=
    ((|a|+|b|+|c|+|d|)*(anisotropicStripWidth C w q+anisotropicStripWidth C w r)) /
      |a*d-b*c|
  have h₀ : 0 ≤ s := zero_le_one.trans hs
  have hR : 0 ≤ |a|+|b|+|c|+|d| := by positivity
  have hK : K (L*s) ≤ s*K L := by
    have hW :
        anisotropicStripWidth C (L*s) q+anisotropicStripWidth C (L*s) r ≤
          s*(anisotropicStripWidth C L q+anisotropicStripWidth C L r) := by
      rw [mul_add]
      exact add_le_add (stripWidth_mul_le C L s hs q) (stripWidth_mul_le C L s hs r)
    calc
      K (L*s) ≤ (|a|+|b|+|c|+|d|)*(s*(anisotropicStripWidth C L q+
          anisotropicStripWidth C L r))/|a*d-b*c| :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW hR) (abs_nonneg _)
      _ = s*K L := by simp only [K,div_eq_mul_inv]; ring
  have hK₀ : 0 ≤ K (L*s) := by
    dsimp only [K,anisotropicStripWidth]
    positivity
  let M : ℝ := ∑ i, ∑ j, |C i j|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  change M*(K (L*s))^2 ≤ s^2*(M*(K L)^2)
  calc
    M*(K (L*s))^2 ≤ M*(s*K L)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK₀ hK 2) hM
    _ = _ := by ring

theorem anisotropicShellCutoff_mul_le (C : Fin 2 → Fin 2 → ℝ) (S : Finset TransverseLattice)
    (L s : ℝ) (hL : 0 ≤ L) (hs : 1 ≤ s) :
    anisotropicShellCutoff C S (L*s) ≤ s^2*anisotropicShellCutoff C S L := by
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have hLinear : 1+L*s ≤ s^2*(1+L) := by
    have hOne : 1 ≤ s^2 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hs 2
    have hStep : L*s ≤ L*s^2 := mul_le_mul_of_nonneg_left (by
      simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hs hs₀) hL
    calc
      1+L*s ≤ s^2+L*s^2 := add_le_add hOne hStep
      _ = _ := by ring
  have hSum :
      ∑ q ∈ shellSymShifts S, ∑ r ∈ shellSymShifts S, anisotropicTwoStripEnergyCap C (L*s) q r ≤
        s^2*(∑ q ∈ shellSymShifts S, ∑ r ∈ shellSymShifts S, anisotropicTwoStripEnergyCap C L q r) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum (fun q _ => Finset.sum_le_sum (fun r _ =>
      anisotropicTwoStripEnergyCap_mul_le C L s hL hs q r))
  unfold anisotropicShellCutoff
  rw [mul_add]
  exact add_le_add hLinear hSum

/-- The source shell width can grow with the matching height, while the
anisotropic separation threshold remains uniform over the small matching
range and over all real transverse phases. -/
theorem exists_uniform_matchedShellCutoff (C : Fin 2 → Fin 2 → ℝ)
    (S : Finset TransverseLattice) (τ₀ L : ℝ) (hL : 0 ≤ L) :
    ∃ γ₀ > 0, ∃ E₀ > 0, ∀ γ ∈ Set.Icc 0 γ₀, ∀ E ≥ E₀,
      anisotropicShellCutoff C S (L*(1+matchedHeight τ₀ γ E)) < E := by
  let K := anisotropicShellCutoff C S L
  have hSum : 0 ≤ ∑ q ∈ shellSymShifts S, ∑ r ∈ shellSymShifts S, anisotropicTwoStripEnergyCap C L q r :=
    Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun r _ =>
      anisotropicTwoStripEnergyCap_nonneg C L q r))
  have hK : 0 < K := by
    change 0 < 1+L+_
    linarith only [hL,hSum]
  refine ⟨1/(4*K),by positivity,4*K*(1+τ₀^2)+1,by positivity,?_⟩
  intro γ hγ E hE
  have hHigh : 4*K*(1+τ₀^2) < E := by linarith only [hE]
  have hs : 1 ≤ 1+matchedHeight τ₀ γ E := by
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hBound := anisotropicShellCutoff_mul_le C S L (1+matchedHeight τ₀ γ E) hL hs
  have hStrict := matchedHeight_quadraticCutoff_lt K τ₀ γ E hK hγ.1 hγ.2 hHigh
  exact hBound.trans_lt (by simpa only [K,mul_comm K] using hStrict)

/-- The finite reference shift graph is collinear at every high-energy
matched shell, uniformly in the real transverse phase. -/
theorem exists_uniform_matchedShell_line_components (C : Fin 2 → Fin 2 → ℝ)
    (hsym : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (S : Finset TransverseLattice) (τ₀ L : ℝ) (hL : 0 ≤ L) :
    ∃ γ₀ > 0, ∃ E₀ > 0, ∀ γ ∈ Set.Icc 0 γ₀, ∀ E ≥ E₀,
      ∀ (β : Fin 2 → ℝ) (m : TransverseLattice),
        let L' := L*(1+matchedHeight τ₀ γ E)
        (∀ n, anisotropicShellComponent C S β E L' m n → n = m) ∨
        ∃ q ∈ shellSymShifts S, q ≠ 0 ∧ ∀ n p,
          anisotropicShellComponent C S β E L' m n →
          anisotropicShellComponent C S β E L' m p → transverseDet q (p-n) = 0 := by
  obtain ⟨γ₀,hγ₀,E₀,hE₀,hCutoff⟩ :=
    exists_uniform_matchedShellCutoff C S τ₀ L hL
  exact ⟨γ₀,hγ₀,E₀,hE₀,fun γ hγ E hE β m =>
    anisotropicShell_components_singleton_or_collinear C hsym hpos S β
      (hCutoff γ hγ E hE).le m⟩

end PeriodicAcoustic.Class66
