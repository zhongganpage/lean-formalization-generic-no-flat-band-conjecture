import PeriodicAcoustic.LowModeMass

/-! Coercivity of the real shifted form on vectors whose low Fourier
coefficients vanish. Energies and momentum bounds here are in physical units. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Fourier support disjoint from the finite target set. -/
def ExteriorModes {k : Phase} (S : Finset Index) (u : FormVector k) : Prop :=
  ∀ n ∈ S, mFourierCoeff u.val n = 0

theorem kinetic_floor_on_exterior {k : Phase} (S : Finset Index) {w : ℝ}
    (hw : ∀ n ∉ S, w ≤ modeWeight k n) (u : FormVector k) (hu : ExteriorModes S u) :
    w * ‖u.val‖^2 ≤ kinetic k (mFourierCoeff u.val) := by
  have h := exterior_mass_bound k S (mFourierCoeff u.val) w hw
    (hasSum_sq_mFourierCoeff u.val).summable (gradient_parseval k u.val u.grad u.grad_coeff).summable
  have hzero : (∑ n ∈ S, ‖mFourierCoeff u.val n‖^2) = 0 :=
    Finset.sum_eq_zero fun n hn => by simp [hu n hn]
  rwa [mass_eq_norm, hzero, sub_zero] at h

/-- Parameterized graph-norm bound. The coefficient c may be chosen uniformly
over phases and energies when the same exterior floor w works for all of them. -/
theorem exterior_graph_coercivity {A : Field} {k : Phase} {a E w c : ℝ}
    (hA : BoundedField A) (hell : RealElliptic A a) (S : Finset Index)
    (hw : ∀ n ∉ S, w ≤ modeWeight k n) (hca : c ≤ a)
    (hcE : E + c ≤ (a - c) * w) (u : FormVector k) (hu : ExteriorModes S u) :
    c * (‖u.val‖^2 + kinetic k (mFourierCoeff u.val)) ≤ (weakForm A u u).re - E * ‖u.val‖^2 := by
  have hfloor := mul_le_mul_of_nonneg_left (kinetic_floor_on_exterior S hw u hu) (sub_nonneg.mpr hca)
  have hmass := mul_le_mul_of_nonneg_right hcE (sq_nonneg ‖u.val‖)
  linarith [weakForm_floor hA hell u]

/-- Largest constant allowed by the two scalar bounds in
`exterior_graph_coercivity`, for a nonnegative exterior momentum floor. -/
def exteriorCoercivityConstant (a E w : ℝ) : ℝ := min a ((a*w - E) / (1+w))

theorem le_exteriorCoercivityConstant_iff {a E w c : ℝ} (hw : 0 ≤ w) :
    c ≤ exteriorCoercivityConstant a E w ↔ c ≤ a ∧ E + c ≤ (a-c)*w := by
  simp only [exteriorCoercivityConstant, le_min_iff, le_div_iff₀ (show 0 < 1+w by linarith)]
  constructor <;> rintro ⟨hca, h⟩ <;> exact ⟨hca, by linarith⟩

theorem exteriorCoercivityConstant_pos {a E w : ℝ} (ha : 0 < a) (hw : 0 ≤ w) (hE : E < a*w) :
    0 < exteriorCoercivityConstant a E w :=
  lt_min ha (div_pos (sub_pos.mpr hE) (by linarith))

/-- A uniform physical Brillouin-zone bound for the complement of the Fourier
cube of radius K, with an explicit coefficient. -/
theorem exterior_cube_graph_coercivity {A : Field} {a E : ℝ} (hA : BoundedField A)
    (hell : RealElliptic A a) (K : ℕ) (k : Phase) (hk : ∀ j, |k j| ≤ Real.pi)
    (u : FormVector k) (hu : ExteriorModes (modeCube K) u) :
    exteriorCoercivityConstant a E ((2*Real.pi*((K : ℝ)+1/2))^2) *
      (‖u.val‖^2 + kinetic k (mFourierCoeff u.val)) ≤ (weakForm A u u).re - E * ‖u.val‖^2 := by
  have hc := (le_exteriorCoercivityConstant_iff (a := a) (E := E)
    (sq_nonneg (2*Real.pi*((K : ℝ)+1/2)))).mp le_rfl
  exact exterior_graph_coercivity hA hell _ (outside_modeCube_floor K k hk) hc.1 hc.2 u hu

/-- One cube works for every real phase in the Brillouin zone and every
energy below B; the graph coercivity constant is half the ellipticity bound. -/
theorem exists_uniform_exterior_cube {A : Field} {a : ℝ} (ha : 0 < a)
    (hA : BoundedField A) (hell : RealElliptic A a) (B : ℝ) :
    ∃ K : ℕ, ∀ k : Phase, (∀ j, |k j| ≤ Real.pi) → ∀ E ≤ B, ∀ u : FormVector k,
      ExteriorModes (modeCube K) u →
      a/2 * (‖u.val‖^2 + kinetic k (mFourierCoeff u.val)) ≤
        (weakForm A u u).re - E * ‖u.val‖^2 := by
  have hhalf : 0 < a/2 := half_pos ha
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 ((B+a/2)/(a/2)))
  have hK₁ : 1 ≤ (K : ℝ) := (le_max_left _ _).trans hK.le
  have hlarge := (div_lt_iff₀ hhalf).mp ((le_max_right _ _).trans_lt hK)
  have hlin : (K : ℝ) ≤ 2*Real.pi*((K : ℝ)+1/2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr Real.two_le_pi) (Nat.cast_nonneg K),
      Real.pi_pos, hK₁]
  have hsq : (K : ℝ) ≤ (2*Real.pi*((K : ℝ)+1/2))^2 :=
    (show (K : ℝ) ≤ (K : ℝ)^2 by nlinarith [mul_nonneg (Nat.cast_nonneg K) (sub_nonneg.mpr hK₁)]).trans
      ((sq_le_sq₀ (Nat.cast_nonneg K) (by positivity)).mpr hlin)
  refine ⟨K, fun k hk E hEB u hu => exterior_graph_coercivity hA hell _ (outside_modeCube_floor K k hk)
    (by linarith) ?_ u hu⟩
  linarith [mul_le_mul_of_nonneg_left hsq hhalf.le]

/-- The homogeneous equation with tests restricted to the exterior has only
the zero value and zero gradients below the exterior threshold. -/
theorem exterior_kernel_trivial {A : Field} {k : Phase} {a E w : ℝ}
    (ha : 0 < a) (hA : BoundedField A) (hell : RealElliptic A a) (S : Finset Index)
    (hw : ∀ n ∉ S, w ≤ modeWeight k n) (hw₀ : 0 ≤ w) (hE : E < a*w)
    (u : FormVector k) (hu : ExteriorModes S u)
    (heq : ∀ v : FormVector k, ExteriorModes S v →
      weakForm A v u = (E : ℂ) * inner ℂ v.val u.val) :
    u.val = 0 ∧ ∀ i, u.grad i = 0 := by
  have he := (le_exteriorCoercivityConstant_iff (a := a) (E := E) hw₀).mp le_rfl
  have hbound := exterior_graph_coercivity hA hell S hw he.1 he.2 u hu
  rw [heq u hu, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hbound
  have hr : (inner ℂ u.val u.val).re = ‖u.val‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u.val).symm
  rw [hr, sub_self] at hbound
  have hv : u.val = 0 := by
    by_contra hn
    have hm := sq_pos_of_pos (norm_pos_iff.mpr hn)
    have hkin : 0 ≤ kinetic k (mFourierCoeff u.val) := tsum_nonneg fun n =>
      mul_nonneg (modeWeight_nonneg _ _) (sq_nonneg _)
    exact (not_lt_of_ge hbound) (mul_pos (exteriorCoercivityConstant_pos ha hw₀ hE)
      (add_pos_of_pos_of_nonneg hm hkin))
  refine ⟨hv, fun i => ?_⟩
  apply mFourierBasis.repr.injective
  rw [map_zero]
  apply lp.ext
  funext n
  rw [mFourierBasis_repr, u.grad_coeff, hv, ← mFourierBasis_repr, map_zero]
  simp

end PeriodicAcoustic
