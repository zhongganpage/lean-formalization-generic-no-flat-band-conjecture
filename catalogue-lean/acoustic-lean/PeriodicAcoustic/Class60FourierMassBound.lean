import PeriodicAcoustic.Class60FullSignedPairing

/-! A weighted mass bound for bounded finite-hop Fourier forms. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class60

def fourierSquareMass (f : Index → ℂ) : ℝ := ∑' n : Index, ‖f n‖ ^ 2

def finiteHopFourierForm (S : Finset Index) (D : Index → Index → ℂ) (f h : Index → ℂ) : ℝ :=
  ∑ g ∈ S, ∑' n : Index, (conj (f n) * D n g * h (n - g)).re

private theorem mul_le_weighted_squares (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    x * y ≤ (t * x ^ 2 + (1 / t) * y ^ 2) / 2 := by
  apply (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr
  apply (mul_le_mul_iff_of_pos_right ht).mp
  have he : (t * x ^ 2 + (1 / t) * y ^ 2) * t - (x * y * 2) * t = (t * x - y) ^ 2 := by
    field_simp
    ring
  exact sub_nonneg.mp (by rw [he]; exact sq_nonneg _)

theorem finiteHopFourierTerm_summable_norm (D : Index → Index → ℂ) (f h : Index → ℂ)
    (hf : Summable fun n : Index => ‖f n‖ ^ 2)
    (hh : Summable fun n : Index => ‖h n‖ ^ 2) (g : Index) {K : ℝ}
    (hK : ∀ n, ‖D n g‖ ≤ K) :
    Summable fun n : Index => ‖(conj (f n) * D n g * h (n - g)).re‖ := by
  let E (n : Index) := (K / 2) * (‖f n‖ ^ 2 + ‖h (n - g)‖ ^ 2)
  have hhg : Summable fun n : Index => ‖h (n - g)‖ ^ 2 :=
    hh.comp_injective (fun _ _ he => sub_left_inj.mp he)
  have hE : Summable E := (hf.add hhg).mul_left _
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  apply hE.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  calc
    _ ≤ ‖conj (f n) * D n g * h (n - g)‖ := Complex.abs_re_le_norm _
    _ = ‖D n g‖ * (‖f n‖ * ‖h (n - g)‖) := by rw [norm_mul, norm_mul, Complex.norm_conj]; ring
    _ ≤ K * (‖f n‖ * ‖h (n - g)‖) :=
      mul_le_mul_of_nonneg_right (hK n) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ K * ((‖f n‖ ^ 2 + ‖h (n - g)‖ ^ 2) / 2) := mul_le_mul_of_nonneg_left
      (by nlinarith only [sq_nonneg (‖f n‖ - ‖h (n - g)‖)]) hK0
    _ = E n := by unfold E; ring

/-- A single tunable Young bound controls all finite hops. In the shell
argument the smaller off-shell mass is multiplied by the window width. -/
theorem finiteHopFourierForm_abs_le (S : Finset Index) (D : Index → Index → ℂ)
    (f h : Index → ℂ) (hf : Summable fun n : Index => ‖f n‖ ^ 2)
    (hh : Summable fun n : Index => ‖h n‖ ^ 2) {K t : ℝ}
    (hK : 0 ≤ K) (ht : 0 < t) (hD : ∀ g ∈ S, ∀ n, ‖D n g‖ ≤ K) :
    |finiteHopFourierForm S D f h| ≤
      (S.card : ℝ) * ((K / 2) * (t * fourierSquareMass f + (1 / t) * fourierSquareMass h)) := by
  let Q (n g : Index) := (conj (f n) * D n g * h (n - g)).re
  have hb (g : Index) (hg : g ∈ S) :
      ‖∑' n : Index, Q n g‖ ≤ (K / 2) * (t * fourierSquareMass f + (1 / t) * fourierSquareMass h) := by
    let E (n : Index) := (K / 2) * (t * ‖f n‖ ^ 2 + (1 / t) * ‖h (n - g)‖ ^ 2)
    have hhg : Summable fun n : Index => ‖h (n - g)‖ ^ 2 :=
      hh.comp_injective (fun _ _ he => sub_left_inj.mp he)
    have hE : Summable E := ((hf.mul_left t).add (hhg.mul_left (1 / t))).mul_left _
    have hQ : Summable fun n => ‖Q n g‖ := finiteHopFourierTerm_summable_norm D f h hf hh g (hD g hg)
    have hShift : (∑' n : Index, ‖h (n - g)‖ ^ 2) = fourierSquareMass h := by
      have hs := (Equiv.addRight (-g)).tsum_eq (fun n : Index => ‖h n‖ ^ 2)
      change (∑' n : Index, ‖h (n + -g)‖ ^ 2) = _ at hs
      simpa only [sub_eq_add_neg, fourierSquareMass] using hs
    have hDom (n : Index) : ‖Q n g‖ ≤ E n := by
      calc
        _ ≤ ‖conj (f n) * D n g * h (n - g)‖ := Complex.abs_re_le_norm _
        _ = ‖D n g‖ * (‖f n‖ * ‖h (n - g)‖) := by
          rw [norm_mul, norm_mul, Complex.norm_conj]
          ring
        _ ≤ K * (‖f n‖ * ‖h (n - g)‖) :=
          mul_le_mul_of_nonneg_right (hD g hg n) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ K * ((t * ‖f n‖ ^ 2 + (1 / t) * ‖h (n - g)‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (mul_le_weighted_squares _ _ ht) hK
        _ = E n := by unfold E; ring
    calc
      _ ≤ ∑' n, ‖Q n g‖ := norm_tsum_le_tsum_norm hQ
      _ ≤ ∑' n, E n := hQ.tsum_le_tsum hDom hE
      _ = _ := by
        dsimp only [E]
        rw [tsum_mul_left, (hf.mul_left t).tsum_add (hhg.mul_left (1 / t)), tsum_mul_left,
          tsum_mul_left, hShift]
        rfl
  unfold finiteHopFourierForm
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∑ g ∈ S, ‖∑' n : Index, Q n g‖ := norm_sum_le _ _
    _ ≤ ∑ _g ∈ S, (K / 2) * (t * fourierSquareMass f + (1 / t) * fourierSquareMass h) :=
      Finset.sum_le_sum hb
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

theorem fourierSquareMass_coeff (f : CellL2) :
    fourierSquareMass (mFourierCoeff f) = ‖f‖ ^ 2 := by
  have h : HasSum (fun n : Index => ‖mFourierCoeff f n‖ ^ 2) (‖f‖ ^ 2) := by
    rw [← mass_eq_norm, mass_fourierCoeff]
    exact hasSum_sq_mFourierCoeff _
  exact h.tsum_eq

end PeriodicAcoustic.Class60
