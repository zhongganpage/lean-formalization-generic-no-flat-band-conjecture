import PeriodicAcoustic.WeakFibre
import PeriodicAcoustic.ResidualPilot

/-! The identity tensor connects the rational certificate to the physical
weak fibre. Its Fourier plane waves are exact eigenvectors at every phase. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- A Fourier plane wave together with its shifted gradient. -/
def modeVector (k : Phase) (n : Index) : FormVector k where
  val := mFourierBasis (d := Fin 3) n
  grad := fun j => (momentum k n j : ℂ) • mFourierBasis (d := Fin 3) n
  grad_coeff := by
    intro j m
    rw [← mFourierBasis_repr, ← mFourierBasis_repr, map_smul, HilbertBasis.repr_self]
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h : m = n
    · subst m; simp
    · simp [lp.single_apply, Pi.single_eq_of_ne h]

def identityField : Field := fun _ i j => if i = j then 1 else 0

theorem identity_form {k : Phase} (v u : FormVector k) :
    weakForm identityField v u = ∑ j, inner ℂ (v.grad j) (u.grad j) := by
  have diag (x : Cell) : pairing identityField x (fun i => v.grad i x)
      (fun j => u.grad j x) = ∑ j, inner ℂ (v.grad j x) (u.grad j x) := by
    simp [pairing, identityField, apply_ite, ite_mul]
  unfold weakForm
  simp_rw [diag]
  rw [integral_finsetSum _ (fun i _ => L2.integrable_inner (𝕜 := ℂ) (v.grad i) (u.grad i))]
  simp only [L2.inner_def]

theorem weakForm_mode_left (k : Phase) (n : Index) (u : FormVector k) :
    weakForm identityField (modeVector k n) u =
      (modeWeight k n : ℂ) * inner ℂ (modeVector k n).val u.val := by
  rw [identity_form]
  simp only [modeVector, modeWeight, Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_left, ← HilbertBasis.repr_apply_apply, mFourierBasis_repr,
    u.grad_coeff, ← HilbertBasis.repr_apply_apply, mFourierBasis_repr]
  simp [sq, mul_assoc]

theorem weakForm_mode_right (k : Phase) (n : Index) (u : FormVector k) :
    weakForm identityField u (modeVector k n) =
      (modeWeight k n : ℂ) * inner ℂ u.val (modeVector k n).val := by
  have h := congrArg (starRingEnd ℂ) (weakForm_mode_left k n u)
  simpa only [identity_form, map_sum, map_mul, inner_conj_symm, Complex.conj_ofReal] using h

theorem identity_mode_present (k : Phase) (n : Index) :
    Present identityField k (modeWeight k n) := by
  exact ⟨modeVector k n, (mFourierBasis (d := Fin 3)).orthonormal.ne_zero n,
    fun v => weakForm_mode_right k n v⟩

/-- The weak eigenvalues at each real phase are precisely the plane-wave energies. -/
theorem identity_present_iff (k : Phase) (E : ℝ) :
    Present identityField k E ↔ ∃ n : Index, modeWeight k n = E := by
  constructor
  · rintro ⟨u, hu, hw⟩
    obtain ⟨n, hn⟩ : ∃ n : Index, mFourierBasis.repr u.val n ≠ 0 := by
      by_contra! h
      apply hu
      apply mFourierBasis.repr.injective
      rw [map_zero]
      exact lp.ext (funext h)
    have ht := hw (modeVector k n)
    rw [weakForm_mode_left] at ht
    change _ * inner ℂ (mFourierBasis (d := Fin 3) n) u.val =
      _ * inner ℂ (mFourierBasis (d := Fin 3) n) u.val at ht
    rw [← HilbertBasis.repr_apply_apply] at ht
    exact ⟨n, Complex.ofReal_injective (mul_right_cancel₀ hn ht)⟩
  · rintro ⟨n, rfl⟩
    exact identity_mode_present k n

theorem periodic_weight_shell (n : Index) :
    modeWeight 0 n = 4 * Real.pi ^ 2 * (ResidualPilot.shell n : ℝ) := by
  simp only [modeWeight, momentum, Pi.zero_apply, add_zero, ResidualPilot.shell,
    Int.cast_sum, Int.cast_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem physical_to_pilot {s : ℚ}
    (h : Present identityField 0 (4 * Real.pi ^ 2 * (s : ℝ))) :
    ResidualPilot.Present s := by
  obtain ⟨u, hu, hw⟩ := h
  refine ⟨mFourierBasis.repr u.val, ?_, ?_⟩
  · intro hz
    apply hu
    apply mFourierBasis.repr.injective
    rwa [map_zero]
  intro n
  have htest := hw (modeVector 0 n)
  rw [weakForm_mode_left, periodic_weight_shell] at htest
  change _ * inner ℂ (mFourierBasis (d := Fin 3) n) u.val =
    _ * inner ℂ (mFourierBasis (d := Fin 3) n) u.val at htest
  rw [← HilbertBasis.repr_apply_apply] at htest
  push_cast at htest
  have hn : (4 * (Real.pi : ℂ) ^ 2) ≠ 0 := by
    norm_num [Real.pi_ne_zero]
  apply mul_left_cancel₀ hn
  simpa only [← mul_assoc] using htest

theorem physical_check_sound {B s : ℚ} {U : ResidualPilot.Trial}
    (h : ResidualPilot.check B s U = true) :
    ¬ Present identityField 0 (4 * Real.pi ^ 2 * (s : ℝ)) :=
  fun he => ResidualPilot.check_sound h (physical_to_pilot he)

theorem physical_half_omitted : ¬ Present identityField 0 (2 * Real.pi ^ 2) := by
  convert physical_check_sound ResidualPilot.half_passes using 2
  push_cast
  ring

theorem physical_first_shell_present : Present identityField 0 (4 * Real.pi ^ 2) := by
  have h : ResidualPilot.shell ResidualPilot.firstMode = 1 := by decide
  simpa [periodic_weight_shell, h] using identity_mode_present 0 ResidualPilot.firstMode

end PeriodicAcoustic
