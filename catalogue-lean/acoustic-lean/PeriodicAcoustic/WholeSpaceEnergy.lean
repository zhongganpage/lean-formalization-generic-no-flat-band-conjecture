import PeriodicAcoustic.BlochWeakPairing

/-! Energy and symmetry of the lifted whole-space weak form. -/

noncomputable section

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Kinetic pairing for the periodically lifted coefficient. -/
def wholeSpaceEnergyForm (A : Field) (hA : BoundedField A) (G F : WholeSpaceFormData) : ℂ :=
  wholeSpaceWeakPairing A hA 0 G F

theorem wholeSpaceWeakPairing_eq_energyForm (A : Field) (hA : BoundedField A) (E : ℝ)
    (G F : WholeSpaceFormData) : wholeSpaceWeakPairing A hA E G F =
      wholeSpaceEnergyForm A hA G F - (E : ℂ) * inner ℂ (G none) (F none) := by
  simp only [wholeSpaceEnergyForm, wholeSpaceWeakPairing, Complex.ofReal_zero, zero_mul, sub_zero]

private theorem integrable_wholeSpace_pairing (A : Field) (hA : BoundedField A) (G F : WholeSpaceFormData) :
    Integrable (fun x : Phase => pairing A (torusProjection x) (fun i => G (some i) x) (fun j => F (some j) x)) volume := by
  let T (i j : Fin 3) := wholeSpaceFieldEntry A hA i j (F (some j))
  have hi (i j : Fin 3) := L2.integrable_inner (𝕜 := ℂ) (G (some i)) (T i j)
  apply (integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))).congr
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j =>
    wholeSpaceFieldEntry_ae A hA i j (F (some j))))] with x hx
  simp only [pairing, T, hx, RCLike.inner_apply, mul_assoc]

theorem wholeSpaceEnergyForm_eq_integral (A : Field) (hA : BoundedField A) (G F : WholeSpaceFormData) :
    wholeSpaceEnergyForm A hA G F =
      ∫ x : Phase, pairing A (torusProjection x) (fun i => G (some i) x) (fun j => F (some j) x) := by
  let T (i j : Fin 3) := wholeSpaceFieldEntry A hA i j (F (some j))
  have hi (i j : Fin 3) := L2.integrable_inner (𝕜 := ℂ) (G (some i)) (T i j)
  calc
    _ = ∑ i, ∑ j, ∫ x : Phase, inner ℂ (G (some i) x) (T i j x) := by
      simp only [wholeSpaceEnergyForm, wholeSpaceWeakPairing, Complex.ofReal_zero, zero_mul, sub_zero,
        L2.inner_def, T]
    _ = ∫ x : Phase, ∑ i, ∑ j, inner ℂ (G (some i) x) (T i j x) := by
      rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))]
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum Finset.univ (fun j _ => hi i j)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j =>
        wholeSpaceFieldEntry_ae A hA i j (F (some j))))] with x hx
      simp only [pairing, T, hx, RCLike.inner_apply, mul_assoc]

theorem wholeSpaceEnergyForm_floor (A : Field) (hA : BoundedField A) {a : ℝ}
    (hell : RealElliptic A a) (F : WholeSpaceFormData) :
    a * (∑ j, ‖F (some j)‖ ^ 2) ≤ (wholeSpaceEnergyForm A hA F F).re := by
  rw [wholeSpaceEnergyForm_eq_integral]
  change _ ≤ RCLike.re (∫ x : Phase,
    pairing A (torusProjection x) (fun i => F (some i) x) (fun j => F (some j) x))
  rw [← integral_re (integrable_wholeSpace_pairing A hA F F)]
  let v (j : Fin 3) (x : Phase) := (inner ℂ (F (some j) x) (F (some j) x)).re
  have hv (j : Fin 3) : Integrable (v j) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (F (some j)) (F (some j))).re
  have hvint (j : Fin 3) : ∫ x : Phase, v j x = ‖F (some j)‖ ^ 2 := by
    change (∫ x : Phase, RCLike.re (inner ℂ (F (some j) x) (F (some j) x))) = _
    rw [integral_re (L2.integrable_inner (F (some j)) (F (some j))), ← L2.inner_def]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  calc
    _ = ∫ x : Phase, a * (∑ j, v j x) := by
      rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hv j)]
      simp only [hvint]
    _ ≤ _ := by
      apply integral_mono_ae ((integrable_finsetSum Finset.univ (fun j _ => hv j)).const_mul a)
        (integrable_wholeSpace_pairing A hA F F).re
      exact Eventually.of_forall (fun x => by
        have hvnorm (j : Fin 3) : v j x = ‖F (some j) x‖ ^ 2 := by
          change RCLike.re (inner ℂ (F (some j) x) (F (some j) x)) = _
          exact (norm_sq_eq_re_inner (𝕜 := ℂ) (F (some j) x)).symm
        change a * (∑ j, v j x) ≤ (pairing A (torusProjection x)
          (fun j => F (some j) x) (fun j => F (some j) x)).re
        simpa only [hvnorm] using pairing_floor hell (torusProjection x) (fun j => F (some j) x))

theorem wholeSpaceEnergyForm_conjugate (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (G F : WholeSpaceFormData) :
    conj (wholeSpaceEnergyForm A hA G F) = wholeSpaceEnergyForm A hA F G := by
  rw [wholeSpaceEnergyForm_eq_integral, wholeSpaceEnergyForm_eq_integral, ← integral_conj]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp only [pairing, map_sum, map_mul, Complex.conj_ofReal, inner_conj_symm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs (torusProjection x) j i]

end PeriodicAcoustic
