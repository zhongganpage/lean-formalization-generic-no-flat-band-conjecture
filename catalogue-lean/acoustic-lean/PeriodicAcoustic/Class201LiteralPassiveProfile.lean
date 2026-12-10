import PeriodicAcoustic.PassivePhasePanelExample
import PeriodicAcoustic.Class31OpticalFourier
import PeriodicAcoustic.SmoothPeriodicScalar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The actual cosine potential has the exact passive range used in
the four-phase and two-phase comparisons in Class 201. -/

noncomputable section

open Set UnitAddTorus

namespace PeriodicAcoustic

/-- The normalized literal passive scalar of Class 201. -/
def class201PassivePotential (c : ℝ) (x : Cell) : ℝ :=
  (c/2) * (1 + (mFourier (![0, 0, 1] : Index) x).re)

theorem class201PassivePotential_finiteRealFourier (c : ℝ) :
    Class31.FiniteRealFourier (class201PassivePotential c) :=
  (Class31.FiniteRealFourier.const (c/2)).mul ((Class31.FiniteRealFourier.const 1).add
    (Class31.FiniteRealFourier.cosMode ![0, 0, 1]))

theorem class201PassivePotential_continuous (c : ℝ) : Continuous (class201PassivePotential c) :=
  continuous_const.mul (continuous_const.add
    (Complex.continuous_re.comp (mFourier (![0, 0, 1] : Index)).continuous))

private theorem class201_passive_character (x : Cell) :
    mFourier (![0, 0, 1] : Index) x = fourier 1 (x 2) := by
  simp [mFourier, Fin.prod_univ_three]

theorem class201PassivePotential_torusProjection (c : ℝ) (x : Phase) :
    class201PassivePotential c (torusProjection x) = c * (1 + Real.cos (2*Real.pi*x 2))/2 := by
  rw [class201PassivePotential, class201_passive_character]
  simp only [torusProjection, fourier_coe_apply, Complex.ofReal_one, div_one, Int.cast_one, mul_one]
  rw [show (2 : ℂ) * Real.pi * Complex.I * x 2 = ((2*Real.pi*x 2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re]
  ring

theorem class201PassivePotential_range {c : ℝ} (hc : 0 < c) :
    range (class201PassivePotential c) = Icc 0 c := by
  ext E
  constructor
  · rintro ⟨x, rfl⟩
    have hAbs : |(mFourier (![0, 0, 1] : Index) x).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans
        (((mFourier (![0, 0, 1] : Index)).norm_coe_le_norm x).trans_eq mFourier_norm)
    obtain ⟨hl, hu⟩ := abs_le.mp hAbs
    exact ⟨mul_nonneg (by positivity) (by linarith only [hl]),
      by unfold class201PassivePotential; nlinarith only [mul_le_mul_of_nonneg_left hu hc.le]⟩
  · intro hE
    have hl : -1 ≤ 2*E/c - 1 := by
      have hE₀ : 0 ≤ E := hE.1
      linarith only [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hE₀) hc.le]
    have hu : 2*E/c - 1 ≤ 1 := by
      have h := (div_le_iff₀ hc).mpr (show 2*E ≤ 2*c by linarith only [hE.2])
      linarith only [h]
    let x : Phase := ![0, 0, Real.arccos (2*E/c - 1)/(2*Real.pi)]
    refine ⟨torusProjection x, ?_⟩
    rw [class201PassivePotential_torusProjection]
    have hx : 2*Real.pi*x 2 = Real.arccos (2*E/c - 1) := by
      change 2*Real.pi*(Real.arccos (2*E/c - 1)/(2*Real.pi)) = _
      field_simp [Real.pi_ne_zero]
    rw [hx, Real.cos_arccos hl hu]
    field_simp
    ring

/-- The explicit mode energies with the actual passive cosine profile,
in units of `4π²`. This is the set produced by the comparison formula. -/
def class201LiteralModeEnergies (c a b : ℝ) : Set ℝ :=
  { E | ∃ m n : ℤ, ∃ x : Cell, E = passivePanelFree a b m n + class201PassivePotential c x }

theorem class201LiteralModeEnergies_eq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    class201LiteralModeEnergies c a b = passivePanelSpectrum c a b := by
  ext E
  constructor
  · rintro ⟨m, n, x, rfl⟩
    change ∃ m n : ℤ, _ ∈ Icc (0 : ℝ) c
    refine ⟨m, n, ?_⟩
    rw [add_sub_cancel_left, ← class201PassivePotential_range hc]
    exact ⟨x, rfl⟩
  · rintro ⟨m, n, hE⟩
    change E - passivePanelFree a b m n ∈ Icc (0 : ℝ) c at hE
    rw [← class201PassivePotential_range hc] at hE
    obtain ⟨x, hx⟩ := hE
    exact ⟨m, n, x, by linarith only [hx]⟩

/-- For every stipulated cosine amplitude the four marked comparisons
have empty intersection even though every pair of real phases intersects. -/
theorem class201LiteralModeEnergies_panel {c : ℝ} (hc₀ : 1/2 < c) (hc₁ : c < 3/4) :
    (⋂ j : Fin 4, class201LiteralModeEnergies c
      (if j.val % 2 = 1 then 1/2 else 0) (if 2 ≤ j.val then 1/2 else 0)) = ∅ ∧
    ∀ a a' b b' : ℝ,
      (class201LiteralModeEnergies c a b ∩ class201LiteralModeEnergies c a' b').Nonempty := by
  have hc : 0 < c := by linarith only [hc₀]
  simp_rw [class201LiteralModeEnergies_eq hc]
  exact ⟨passivePanel_four_spectra_disjoint hc₁, passivePanel_pair_intersects hc₀.le⟩

end PeriodicAcoustic
