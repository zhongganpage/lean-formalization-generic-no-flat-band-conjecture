import PeriodicAcoustic.PeriodicGroundSimplicity
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A compact family of normalized minimizing sequences gives the ordinary
stiffness derivative whenever all ground states share the same kinetic energy. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Remark066

open Class18 Class69
open private weakGround_of_rayleigh_equality from PeriodicAcoustic.PeriodicGroundSimplicity

def IsNormalizedCircleGroundState (a : ℝ) (V : C(UnitAddCircle,ℝ)) (u : frozenCircleGraph) : Prop :=
  ‖frozenCircleValue u‖ = 1 ∧ ∀ v,
    inner ℂ v (circleGroundPencil a V u) = (normalizedCircleGroundEnergy a V : ℂ) *
      inner ℂ (frozenCircleValue v) (frozenCircleValue u)

private def kinetic (u : frozenCircleGraph) : ℝ := ‖frozenCircleMomentum u‖ ^ 2

private def potential (V : C(UnitAddCircle,ℝ)) (u : frozenCircleGraph) : ℝ :=
  (inner ℂ (frozenCircleValue u) (axialCircleProfileMultiplier V (frozenCircleValue u))).re

private def energy (a : ℝ) (V : C(UnitAddCircle,ℝ)) (u : frozenCircleGraph) : ℝ :=
  (inner ℂ u (circleGroundPencil a V u)).re

private theorem re_inner_self_eq_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) : (inner ℂ u u).re = ‖u‖ ^ 2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm

private theorem energy_eq (a : ℝ) (V : C(UnitAddCircle,ℝ)) (u : frozenCircleGraph) :
    energy a V u = a * kinetic u + potential V u := by
  rw [energy, circleGroundPencil_pairing, Complex.add_re, Complex.re_ofReal_mul, re_inner_self_eq_sq]
  rfl

private theorem ground_energy_eq {a : ℝ} {V : C(UnitAddCircle,ℝ)} {u : frozenCircleGraph}
    (hu : IsNormalizedCircleGroundState a V u) : energy a V u = normalizedCircleGroundEnergy a V := by
  rw [energy, hu.2 u, Complex.re_ofReal_mul, re_inner_self_eq_sq, hu.1, one_pow, mul_one]

private theorem ground_energy_le {a : ℝ} (ha : 0 < a) (V : C(UnitAddCircle,ℝ))
    (u : frozenCircleGraph) (hu : ‖frozenCircleValue u‖ = 1) : normalizedCircleGroundEnergy a V ≤ energy a V u := by
  obtain ⟨_, _, h, _⟩ := normalizedCircleGroundEnergy_attained ha V
  simpa [energy, hu] using h u

private theorem ground_state_of_minimizer {a : ℝ} (ha : 0 < a) (V : C(UnitAddCircle,ℝ))
    (u : frozenCircleGraph) (hu : ‖frozenCircleValue u‖ = 1)
    (he : energy a V u = normalizedCircleGroundEnergy a V) : IsNormalizedCircleGroundState a V u := by
  obtain ⟨_, _, hmin, _⟩ := normalizedCircleGroundEnergy_attained ha V
  exact ⟨hu, weakGround_of_rayleigh_equality V hmin u (by simpa [energy,hu] using he)⟩

private theorem ground_comparison {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (V : C(UnitAddCircle,ℝ))
    {u v : frozenCircleGraph} (hu : IsNormalizedCircleGroundState a V u)
    (hv : IsNormalizedCircleGroundState b V v) :
    (b-a)*kinetic v ≤ normalizedCircleGroundEnergy b V - normalizedCircleGroundEnergy a V ∧
      normalizedCircleGroundEnergy b V - normalizedCircleGroundEnergy a V ≤ (b-a)*kinetic u := by
  have h₁ := ground_energy_le ha V v hv.1
  have h₂ := ground_energy_le hb V u hu.1
  have h₃ := ground_energy_eq hu
  have h₄ := ground_energy_eq hv
  rw [energy_eq] at h₁ h₂ h₃ h₄
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

private theorem absolute_slope_error_le {a b κ κ' d : ℝ} (hab : b ≠ a)
    (hl : (b-a)*κ' ≤ d) (hr : d ≤ (b-a)*κ) :
    |d/(b-a)-κ| ≤ |κ'-κ| := by
  rcases lt_or_gt_of_ne hab with h | h
  · have h' : b-a < 0 := sub_neg.mpr h
    have h₁ : d/(b-a) ≤ κ' := (div_le_iff_of_neg h').mpr (by simpa [mul_comm] using hl)
    have h₂ : κ ≤ d/(b-a) := (le_div_iff_of_neg h').mpr (by simpa [mul_comm] using hr)
    rw [abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonneg (sub_nonneg.mpr (h₂.trans h₁))]
    exact sub_le_sub_right h₁ _
  · have h' : 0 < b-a := sub_pos.mpr h
    have h₁ : κ' ≤ d/(b-a) := (le_div_iff₀ h').mpr (by simpa [mul_comm] using hl)
    have h₂ : d/(b-a) ≤ κ := (div_le_iff₀ h').mpr (by simpa [mul_comm] using hr)
    rw [abs_of_nonpos (sub_nonpos.mpr h₂), abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂))]
    linarith only [h₁]

private theorem potential_lower (V : C(UnitAddCircle,ℝ)) (u : frozenCircleGraph)
    (hu : ‖frozenCircleValue u‖ = 1) : -‖axialCircleProfileMultiplier V‖ ≤ potential V u := by
  let f := frozenCircleValue u
  let W := axialCircleProfileMultiplier V
  have h := (Complex.abs_re_le_norm (inner ℂ f (W f))).trans
    ((norm_inner_le_norm (𝕜 := ℂ) f (W f)).trans
      (mul_le_mul_of_nonneg_left (W.le_opNorm f) (norm_nonneg f)))
  change |potential V u| ≤ ‖f‖ * (‖W‖ * ‖f‖) at h
  change ‖f‖ = 1 at hu
  rw [hu, mul_one, one_mul] at h
  exact (abs_le.mp h).1

private theorem corresponding_ground_kinetics_near
    {a : ℝ} (ha : 0 < a) (V : C(UnitAddCircle,ℝ)) (u₀ : frozenCircleGraph)
    (hu₀ : IsNormalizedCircleGroundState a V u₀)
    (hsame : ∀ u : frozenCircleGraph, IsNormalizedCircleGroundState a V u → kinetic u = kinetic u₀)
    (hcompact : ∀ u : ℕ → frozenCircleGraph, (∀ n, ‖frozenCircleValue (u n)‖ = 1) →
      Tendsto (fun n => energy a V (u n)) atTop (𝓝 (normalizedCircleGroundEnergy a V)) →
      ∃ (σ : ℕ → ℕ) (v : frozenCircleGraph), StrictMono σ ∧
        Tendsto (u ∘ σ) atTop (𝓝 v) ∧ ‖frozenCircleValue v‖ = 1 ∧
          energy a V v = normalizedCircleGroundEnergy a V)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 a, ∀ v : frozenCircleGraph, IsNormalizedCircleGroundState b V v →
      |kinetic v - kinetic u₀| < ε := by
  classical
  by_contra hbad
  let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hcounter (n : ℕ) : ∃ (b : ℝ) (v : frozenCircleGraph),
      dist b a < min (a/2) (min 1 (δ n)) ∧ IsNormalizedCircleGroundState b V v ∧
        ε ≤ |kinetic v - kinetic u₀| := by
    have hd : 0 < min (a/2) (min 1 (δ n)) := lt_min (half_pos ha) (lt_min zero_lt_one (by dsimp [δ]; positivity))
    by_contra! h
    apply hbad
    exact Metric.eventually_nhds_iff.mpr ⟨_, hd, fun b hb v hv => h b v hb hv⟩
  choose b u hbu hstate herr using hcounter
  have hbpos (n : ℕ) : a/2 < b n := by
    have h := (hbu n).trans_le (min_le_left _ _)
    rw [Real.dist_eq] at h
    linarith only [(abs_lt.mp h).1]
  have hbabs (n : ℕ) : |b n - a| < 1 := by
    rw [← Real.dist_eq]
    exact (hbu n).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdist0 : Tendsto (fun n => |b n - a|) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _) _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    intro n
    rw [← Real.dist_eq]
    exact (hbu n).le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let e := normalizedCircleGroundEnergy a V
  let K := kinetic u₀
  let B := (|e| + K + ‖axialCircleProfileMultiplier V‖) / (a/2)
  have hK : 0 ≤ K := sq_nonneg _
  have hbound (n : ℕ) : kinetic (u n) ≤ B := by
    have hs := (ground_comparison ha ((half_pos ha).trans (hbpos n)) V hu₀ (hstate n)).2
    have hE := ground_energy_eq (hstate n)
    rw [energy_eq] at hE
    have hV := potential_lower V (u n) (hstate n).1
    have hab : (b n-a)*K ≤ K := mul_le_of_le_one_left hK ((le_abs_self _).trans (hbabs n).le)
    apply (le_div_iff₀ (half_pos ha)).mpr
    have hk := mul_le_mul_of_nonneg_right (hbpos n).le (sq_nonneg ‖frozenCircleMomentum (u n)‖)
    change (a/2) * kinetic (u n) ≤ b n * kinetic (u n) at hk
    rw [mul_comm]
    linarith only [hs, hE, hV, hab, hk, le_abs_self e]
  have hform (n : ℕ) : 0 ≤ energy a V (u n) - e ∧
      energy a V (u n) - e ≤ |b n-a| * (K+B) := by
    refine ⟨sub_nonneg.mpr (ground_energy_le ha V _ (hstate n).1), ?_⟩
    have hs := (ground_comparison ha ((half_pos ha).trans (hbpos n)) V hu₀ (hstate n)).2
    have hE := ground_energy_eq (hstate n)
    rw [energy_eq] at hE ⊢
    calc
      _ ≤ (b n-a)*(K-kinetic (u n)) := by linarith only [hs, hE]
      _ ≤ |(b n-a)*(K-kinetic (u n))| := le_abs_self _
      _ = |b n-a| * |K-kinetic (u n)| := abs_mul _ _
      _ ≤ |b n-a| * (K+B) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc
          _ ≤ |K| + |kinetic (u n)| := by
            simpa only [sub_eq_add_neg, abs_neg] using abs_add_le K (-kinetic (u n))
          _ ≤ K+B := by
            have hk : 0 ≤ kinetic (u n) := sq_nonneg _
            rw [abs_of_nonneg hK, abs_of_nonneg hk]
            exact add_le_add (le_refl K) (hbound n)
  have hseq : Tendsto (fun n => energy a V (u n)) atTop (𝓝 e) := by
    have hr : Tendsto (fun n => |b n-a| * (K+B)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hdist0.mul_const (K+B)
    have h := squeeze_zero (fun n => (hform n).1) (fun n => (hform n).2) hr
    simpa only [sub_add_cancel, zero_add] using h.add (tendsto_const_nhds (x := e))
  obtain ⟨σ, v, _, hlimit, hv, hvE⟩ := hcompact u (fun n => (hstate n).1) hseq
  have hvK := hsame v (ground_state_of_minimizer ha V v hv hvE)
  have hKcont : Continuous kinetic := frozenCircleMomentum.continuous.norm.pow 2
  have hKlimit := (hKcont.tendsto v).comp hlimit
  rw [hvK] at hKlimit
  have hnear := (Metric.tendsto_nhds.mp hKlimit ε hε).exists
  obtain ⟨n, hn⟩ := hnear
  exact (not_lt_of_ge (herr (σ n))) (by simpa [Function.comp_def, Real.dist_eq] using hn)

/-- Compactness of normalized minimizing sequences and uniqueness of their
kinetic energy give the derivative at the chosen positive stiffness. -/
theorem normalizedCircleGroundEnergy_hasDerivAt_of_kinetic_unique_of_compact
    {a : ℝ} (ha : 0 < a) (V : C(UnitAddCircle,ℝ)) (u₀ : frozenCircleGraph)
    (hu₀ : IsNormalizedCircleGroundState a V u₀)
    (hsame : ∀ u : frozenCircleGraph, IsNormalizedCircleGroundState a V u →
      ‖frozenCircleMomentum u‖ ^ 2 = ‖frozenCircleMomentum u₀‖ ^ 2)
    (hcompact : ∀ u : ℕ → frozenCircleGraph, (∀ n, ‖frozenCircleValue (u n)‖ = 1) →
      Tendsto (fun n => (inner ℂ (u n) (circleGroundPencil a V (u n))).re) atTop
        (𝓝 (normalizedCircleGroundEnergy a V)) →
      ∃ (σ : ℕ → ℕ) (v : frozenCircleGraph), StrictMono σ ∧
        Tendsto (u ∘ σ) atTop (𝓝 v) ∧ ‖frozenCircleValue v‖ = 1 ∧
          (inner ℂ v (circleGroundPencil a V v)).re = normalizedCircleGroundEnergy a V) :
    HasDerivAt (fun b => normalizedCircleGroundEnergy b V) (‖frozenCircleMomentum u₀‖ ^ 2) a := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnear := corresponding_ground_kinetics_near ha V u₀ hu₀ hsame hcompact ε hε
  have hpos : ∀ᶠ b : ℝ in 𝓝 a, 0 < b := Ioi_mem_nhds ha
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
    hpos.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hh hne
  obtain ⟨u, hnorm, _, heq⟩ := normalizedCircleGroundEnergy_attained hh V
  have hu : IsNormalizedCircleGroundState b V u := ⟨hnorm, heq⟩
  have hs := ground_comparison ha hh V hu₀ hu
  rw [Real.dist_eq, slope_def_field]
  exact (absolute_slope_error_le hne hs.1 hs.2).trans_lt (hb u hu)

end PeriodicAcoustic.Remark066
