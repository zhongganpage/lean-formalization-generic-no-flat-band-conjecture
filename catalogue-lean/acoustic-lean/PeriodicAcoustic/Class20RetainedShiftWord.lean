import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! The finite words of a local normal-form stage remain inside the
available real momentum collar. -/

noncomputable section

open Set Metric

namespace PeriodicAcoustic.Class20

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem norm_list_sum_le_length (L : List E) {K : ℝ}
    (hK : ∀ g ∈ L, ‖g‖ ≤ K) : ‖L.sum‖ ≤ (L.length : ℝ)*K := by
  induction L with
  | nil => simp
  | cons g L ih =>
    have hg := hK g (List.mem_cons_self ..)
    have hRest := ih (fun p hp => hK p (List.mem_cons_of_mem _ hp))
    calc
      ‖(g::L).sum‖ ≤ ‖g‖+‖L.sum‖ := norm_add_le _ _
      _ ≤ K+(L.length : ℝ)*K := add_le_add hg hRest
      _ = ((g::L).length : ℝ)*K := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; ring

/-- A retained word with at most 2N short shifts and one long
shift displaces scaled real momentum by at most 6πa/C. -/
theorem norm_retainedShiftWord_le (short : List E) (long : E) (N : ℕ)
    {h K C a : ℝ} (hh : 0 < h) (hK : 0 < K) (hC : 0 < C)
    (hN : (N : ℝ) ≤ a/(C*h*K)) (hShort : short.length ≤ 2*N)
    (hBound : ∀ g ∈ short, ‖g‖ ≤ K) (hLong : ‖long‖ ≤ a/(C*h)) :
    ‖((2*Real.pi*h) : ℝ) • (short.sum+long)‖ ≤ 6*Real.pi*a/C := by
  have hLength : (short.length : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast hShort
  have hShortNorm := (norm_list_sum_le_length short hBound).trans
    (mul_le_mul_of_nonneg_right hLength hK.le)
  have hNK : (N : ℝ)*h*K ≤ a/C := by
    apply (le_div_iff₀ hC).2
    have h := (le_div_iff₀ (by positivity : 0 < C*h*K)).mp hN
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*h)]
  calc
    _ ≤ (2*Real.pi*h)*(2*(N : ℝ)*K+a/(C*h)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hShortNorm hLong))
        (by positivity)
    _ = (4*Real.pi)*((N : ℝ)*h*K)+2*Real.pi*a/C := by field_simp [hh.ne',hC.ne']; ring
    _ ≤ (4*Real.pi)*(a/C)+2*Real.pi*a/C :=
      add_le_add_left (mul_le_mul_of_nonneg_left hNK (by positivity : 0 ≤ 4*Real.pi)) _
    _ = 6*Real.pi*a/C := by ring

/-- Every such word stays in the preceding real collar when the
available radius is the stage margin and the cutoff constant is large. -/
theorem retainedShiftWord_mem_collar {U : Set E} {z : E}
    (short : List E) (long : E) (N : ℕ)
    {h K C a : ℝ} (hh : 0 < h) (hK : 0 < K) (hC : 6*Real.pi ≤ C) (ha : 0 ≤ a)
    (hN : (N : ℝ) ≤ a/(C*h*K)) (hShort : short.length ≤ 2*N)
    (hBound : ∀ g ∈ short, ‖g‖ ≤ K) (hLong : ‖long‖ ≤ a/(C*h)) (hBall : closedBall z a ⊆ U) :
    z-((2*Real.pi*h) : ℝ) • (short.sum+long) ∈ U := by
  have hC₀ : 0 < C := (by positivity : 0 < 6*Real.pi).trans_le hC
  apply hBall
  rw [mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg]
  exact (norm_retainedShiftWord_le short long N hh hK hC₀ hN hShort hBound hLong).trans
    ((div_le_iff₀ hC₀).2 (by
      rw [mul_comm a C]
      exact mul_le_mul_of_nonneg_right hC ha))

end PeriodicAcoustic.Class20
