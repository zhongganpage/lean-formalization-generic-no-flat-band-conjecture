import PeriodicAcoustic.Class43FibreSpectralShell
import PeriodicAcoustic.InertiaBracket

/-! One-sided variance estimates in the periodic gauge. -/

noncomputable section

open Set UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Remark158

private theorem re_inner_self_eq_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : (inner ℂ x x).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

/-- The one-sided variance inequality for an orthogonal spectral projection.
The test uses the part of the projection perpendicular to the source state. -/
theorem projection_mass_le_of_centered_residual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (u z : H) (hu : ‖u‖ = 1) (hcenter : (inner ℂ u z).re = 0)
    {gap variance : ℝ} (hgap : 0 < gap) (hvariance : ‖z‖ ^ 2 ≤ variance)
    (hproj : (inner ℂ (S.starProjection u) z).re ≤ -gap * ‖S.starProjection u‖ ^ 2) :
    ‖S.starProjection u‖ ^ 2 ≤ variance / (variance + gap ^ 2) := by
  let w := S.starProjection u
  let p := ‖w‖ ^ 2
  have hvar : 0 ≤ variance := (sq_nonneg _).trans hvariance
  have hp : 0 ≤ p := sq_nonneg _
  have hden : 0 < variance + gap ^ 2 := add_pos_of_nonneg_of_pos hvar (sq_pos_of_pos hgap)
  have hwu : (inner ℂ w u).re = p := by
    exact S.re_inner_starProjection_eq_normSq u
  have hn : ‖w - (p : ℂ) • u‖ ^ 2 = p * (1 - p) := by
    have hsm : inner ℂ w ((p : ℂ) • u) = (p : ℂ) * inner ℂ w u := inner_smul_right w u _
    rw [norm_sub_sq (𝕜 := ℂ), hsm, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, hwu, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hp, hu, mul_one]
    change p - 2 * (p * p) + p ^ 2 = _
    ring
  have hz : (inner ℂ (w - (p : ℂ) • u) z).re = (inner ℂ w z).re := by
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, Complex.sub_re,
      Complex.re_ofReal_mul, hcenter, mul_zero, sub_zero]
  have hc : gap * p ≤ ‖w - (p : ℂ) • u‖ * ‖z‖ := by
    have h : (inner ℂ w z).re ≤ -gap * p := hproj
    calc
      _ ≤ -(inner ℂ (w - (p : ℂ) • u) z).re := by rw [hz]; linarith only [h]
      _ ≤ |(inner ℂ (w - (p : ℂ) • u) z).re| := neg_le_abs _
      _ ≤ ‖inner ℂ (w - (p : ℂ) • u) z‖ := Complex.abs_re_le_norm _
      _ ≤ _ := norm_inner_le_norm (𝕜 := ℂ) _ _
  change p ≤ variance / (variance + gap ^ 2)
  rcases hp.eq_or_lt with hz | hposp
  · rw [← hz]
    exact div_nonneg hvar hden.le
  have hsq := (sq_le_sq₀ (mul_nonneg hgap.le hp) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hc
  rw [mul_pow, mul_pow, hn] at hsq
  have hp' : 0 ≤ p * (1 - p) := hn ▸ sq_nonneg _
  have hmul := hsq.trans (mul_le_mul_of_nonneg_left hvariance hp')
  have hfact : p * (gap ^ 2 * p) ≤ p * ((1 - p) * variance) := by
    calc
      _ = gap ^ 2 * p ^ 2 := by ring
      _ ≤ (p * (1 - p)) * variance := hmul
      _ = _ := by ring
  have hc' := le_of_mul_le_mul_left hfact hposp
  apply (le_div_iff₀ hden).mpr
  nlinarith only [hc']


open Class43
open private ShellEnergy ShellComponents realFibreShellSum shellSum_graph from
  PeriodicAcoustic.Class43FibreSpectralShell

/-- The bound applies to the full low-energy spectral projector of the displaced fibre. -/
theorem fibreShell_projection_mass_le_of_centered_residual
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (lo hi μ variance : ℝ)
    (hgap : hi < μ) (u : FormVector k) (hu : ‖u.val‖ = 1) (y : CellL2)
    (hy : ∀ v : FormVector k, weakForm A v u = inner ℂ v.val y)
    (hmean : (inner ℂ u.val y).re = μ) (hvar : ‖y - (μ : ℂ) • u.val‖ ^ 2 ≤ variance) :
    ‖realFibreSpectralShellProjection A hA a ha hell hs k lo hi u.val‖ ^ 2 ≤
      variance / (variance + (μ - hi) ^ 2) := by
  let S := realFibreSpectralShell A hA a ha hell hs k lo hi
  let w := S.starProjection u.val
  have hw : w ∈ S := by change (S.orthogonalProjectionOnto u.val : CellL2) ∈ S; exact Subtype.property _
  obtain ⟨c, hc⟩ := hw
  let d : ShellComponents A hA a ha hell hs k lo hi := fun E => (E.1 : ℂ) • c E
  let q := realFibreShellSum A hA a ha hell hs k lo hi d
  have hq : q ∈ S := ⟨d, rfl⟩
  have hg : (w, q) ∈ (realFibreOperator A hA a ha hell k).graph := by
    change realFibreShellSum A hA a ha hell hs k lo hi c = w at hc
    rw [← hc]
    exact shellSum_graph A hA a ha hell hs k lo hi c
  obtain ⟨v, hv, hvq⟩ := (realFibreOperator_mem_graph_iff_weak A hA a ha hell k w q).mp hg
  obtain ⟨v', hv', _, hvceiling⟩ := realFibreSpectralShell_weak_rayleigh A hA a ha hell hs k lo hi (show w ∈ S from ⟨c, hc⟩)
  have hvv' : v = v' := FormVector.val_injective k (hv.trans hv'.symm)
  have hvceil : (weakForm A v v).re ≤ hi * ‖w‖ ^ 2 := by rwa [hvv']
  have horthq : inner ℂ q u.val = inner ℂ q w := by
    have h := S.starProjection_inner_eq_zero u.val q hq
    rw [inner_sub_left, sub_eq_zero] at h
    simpa only [map_eq_zero, inner_conj_symm] using congrArg (starRingEnd ℂ) h
  have hwy : (inner ℂ w y).re ≤ hi * ‖w‖ ^ 2 := by
    calc
      _ = (weakForm A v u).re := by rw [hy, hv]
      _ = (inner ℂ q u.val).re := by rw [← Inertia.weakForm_conjugate hs v u, hvq, inner_conj_symm]
      _ = (weakForm A v v).re := by rw [horthq, hvq, hv]; exact inner_re_symm (𝕜 := ℂ) q w
      _ ≤ _ := hvceil
  have hnorm : (inner ℂ u.val u.val).re = 1 := by rw [re_inner_self_eq_sq, hu, one_pow]
  have hwu : (inner ℂ w u.val).re = ‖w‖ ^ 2 := S.re_inner_starProjection_eq_normSq u.val
  have hc₀ : (inner ℂ u.val (y - (μ : ℂ) • u.val)).re = 0 := by
    have h : inner ℂ u.val ((μ : ℂ) • u.val) = (μ : ℂ) * inner ℂ u.val u.val := inner_smul_right _ _ _
    rw [inner_sub_right, h, Complex.sub_re, Complex.re_ofReal_mul, hnorm, hmean, mul_one, sub_self]
  have hc₁ : (inner ℂ w (y - (μ : ℂ) • u.val)).re ≤ -(μ - hi) * ‖w‖ ^ 2 := by
    have h : inner ℂ w ((μ : ℂ) • u.val) = (μ : ℂ) * inner ℂ w u.val := inner_smul_right _ _ _
    rw [inner_sub_right, h, Complex.sub_re, Complex.re_ofReal_mul, hwu]
    linarith only [hwy]
  exact projection_mass_le_of_centered_residual S _ _ hu hc₀ (sub_pos.mpr hgap) hvar hc₁


end PeriodicAcoustic.Remark158
