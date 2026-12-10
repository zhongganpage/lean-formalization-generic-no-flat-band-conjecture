import PeriodicAcoustic.RationalSoundness
import PeriodicAcoustic.ResidualCompleteness
import Mathlib.Topology.Algebra.Order.Archimedean

/-! For rational cosine data at a fixed rational phase and energy, eventual
certification can be achieved by the executable checker. -/

noncomputable section

open Set
open scoped BigOperators

namespace PeriodicAcoustic.RationalTensor

private theorem residual_real_trial (A : RationalTensor) (q : Fin 3 → ℚ) (s : ℚ)
    (F : Finset Index) (U : Index → Index → ℂ) (m n : Index) :
    A.toTrig.residual (realPhase q) (s : ℝ) F (fun j l => ((U j l).re : ℂ)) m n =
      ((A.toTrig.residual (realPhase q) (s : ℝ) F U m n).re : ℂ) := by
  have hreal (j : Index) :
      A.toTrig.normalizedEntry (realPhase q) m j - (if m = j then ((s : ℝ) : ℂ) else 0) =
        (((A.normalizedEntry q m j : ℝ) - (if m = j then (s : ℝ) else 0) : ℝ) : ℂ) := by
    rw [A.normalizedEntry_cast]
    split <;> simp
  unfold TrigTensor.residual
  simp only [hreal, Complex.sub_re, Complex.re_sum,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Complex.ofReal_sub, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  split <;> rfl

theorem exists_rational_trial_of_strict (A : RationalTensor) (q : Fin 3 → ℚ) (s a : ℚ)
    (K : ℕ) (F : Finset Index) (ha : 0 < a) (hq : ∀ i, |q i| ≤ 1/2)
    {U : Index → Index → ℂ}
    (htest : A.toTrig.strictResidualTest (realPhase q) (s : ℝ) (a : ℝ) K F U) :
    ∃ Ur : Index → Index → ℚ, A.passes q s a K F (A.rows (cube K) F) Ur = true := by
  let T := A.toTrig.residualRows (modeCube K) F
  let w : ℝ := (a : ℝ) * ((K : ℝ) + 1/2)^2
  let g (V : Index → Index → ℝ) : ℝ := w * (1 - ∑ n ∈ modeCube K, ∑ m ∈ T,
    ‖A.toTrig.residual (realPhase q) (s : ℝ) F (fun j l => (V j l : ℂ)) m n‖^2)
  have hw : 0 ≤ w := by dsimp [w]; exact mul_nonneg (by exact_mod_cast ha.le) (sq_nonneg _)
  have hcmp :
      (∑ n ∈ modeCube K, ∑ m ∈ T,
        ‖A.toTrig.residual (realPhase q) (s : ℝ) F (fun j l => ((U j l).re : ℂ)) m n‖^2) ≤
      ∑ n ∈ modeCube K, ∑ m ∈ T, ‖A.toTrig.residual (realPhase q) (s : ℝ) F U m n‖^2 := by
    refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
    rw [A.residual_real_trial, Complex.norm_real, Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _)
  have hg : (s : ℝ) < g (fun j l => (U j l).re) :=
    htest.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hcmp 1) hw)
  have hcont : Continuous g := by
    unfold g TrigTensor.residual
    fun_prop
  let embed (V : Index → Index → ℚ) : Index → Index → ℝ := fun j l => V j l
  have hd : DenseRange embed :=
    DenseRange.piMap fun _ : Index => DenseRange.piMap fun _ : Index => Rat.denseRange_cast
  have hopen : IsOpen {V | (s : ℝ) < g V} := isOpen_lt continuous_const hcont
  obtain ⟨V, hVr⟩ := hd.exists_mem_open hopen ⟨_, hg⟩
  refine ⟨V, (A.passes_iff _ _ _ _ _ _ _).mpr ⟨ha, hq, ?_, ?_⟩⟩
  · rw [cube_eq_modeCube]
  · have ht : (s : ℝ) < w * (1 - (A.frobenius q s K F (A.rows (cube K) F) V : ℝ)) := by
      change (s : ℝ) < g (embed V) at hVr
      have hT : T = A.rows (cube K) F := by
        rw [cube_eq_modeCube, rows_eq_residualRows]
      simpa only [g, embed, hT, Complex.ofReal_ratCast, A.frobenius_cast] using hVr
    exact (Rat.cast_lt (K := ℝ)).mp (by simpa [w] using ht)

/-- At fixed rational data, the Boolean checker eventually succeeds exactly
at omitted energies. The proposed ellipticity and mass reserve are hypotheses. -/
theorem omitted_iff_eventual_passes (A : RationalTensor) (q : Fin 3 → ℚ) (s a : ℚ)
    (K : ℕ) (ha : 0 < a) (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hq : ∀ i, |q i| ≤ 1/2) (hreserve : s < a * ((K : ℚ) + 1/2)^2) :
    (¬ Present A.toTrig.field (physicalPhase (realPhase q)) (4 * Real.pi^2 * (s : ℝ))) ↔
      ∃ J₀ ≥ K, ∀ J ≥ J₀, ∃ U : Index → Index → ℚ,
        A.passes q s a K (cube J) (A.rows (cube K) (cube J)) U = true := by
  constructor
  · intro homit
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
    have hq' i : |realPhase q i| ≤ 1/2 := by
      simpa [realPhase] using (Rat.cast_le (K := ℝ)).mpr (hq i)
    have hr : (s : ℝ) < (a : ℝ) * ((K : ℝ) + 1/2)^2 := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr hreserve
    obtain ⟨J₀, hK, U, hU⟩ := (A.toTrig.omitted_iff_eventual_residual_test
      (realPhase q) (s : ℝ) (a : ℝ) K ha' hell hq' hr).mp homit
    refine ⟨J₀, hK, fun J hJ =>
      A.exists_rational_trial_of_strict q s a K (cube J) ha hq (U := U) ?_⟩
    rw [cube_eq_modeCube]
    exact hU J hJ
  · rintro ⟨J₀, _, hU⟩
    obtain ⟨U, h⟩ := hU J₀ le_rfl
    exact A.omitted_of_passes q s a K _ _ U hell h

end PeriodicAcoustic.RationalTensor
