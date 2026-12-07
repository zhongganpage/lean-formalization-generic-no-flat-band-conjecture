import FlatBands.TorusTheorem

/-!
# The identity-matrix perturbation

Rescaling the affine identity path gives a free Bloch form at a finite
parameter. Its periodic and single-direction antiperiodic energies are
disjoint by congruence modulo four.
-/

noncomputable section

open MeasureTheory Set Filter UnitAddTorus
open scoped BigOperators MeasureTheory ComplexConjugate InnerProductSpace lp

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

namespace FlatBands.TorusFibre

open FourierTorus

variable {n : ℕ}

/-- Multiplication by the entry of the coefficient field perturbed by `s I`. -/
def identityMulA (D : Coefficients n) (s : ℂ) (i j : Fin n) : L2T n →L[ℂ] L2T n :=
  D.mulA i j + if i = j then s • ContinuousLinearMap.id ℂ _ else 0

lemma identityMulA_coeFn (D : Coefficients n) (s : ℂ) (i j : Fin n) (f : L2T n) :
    identityMulA D s i j f =ᵐ[volume]
      (fun x : T n => (D.A i j x + if i = j then s else 0) * f x) := by
  by_cases hij : i = j
  · subst j
    simpa [identityMulA, shiftedMulA] using shiftedMulA_coeFn D i s i i f
  · have hji : j ≠ i := fun h => hij h.symm
    simpa [identityMulA, shiftedMulA, hij, hji] using shiftedMulA_coeFn D i s i j f

/-- The fibre form of the free Bloch Laplacian. -/
def freeFibreForm (k : Fin n → ℝ) : Form n := ∑ j, axialForm k j

@[simp]
lemma freeFibreForm_apply (k : Fin n → ℝ) (v u : H1Torus n) :
    freeFibreForm k v u = ∑ j, axialForm k j v u := by
  simp [freeFibreForm]

/-- The physical fibre form for `A + s I`. -/
def identityBlochForm (D : Coefficients n) (k : Fin n → ℝ) (s : ℂ) : Form n :=
  principalForm k (identityMulA D s) + potentialForm D

lemma identityBlochForm_eq_affine (D : Coefficients n) (k : Fin n → ℝ) (s : ℂ) :
    identityBlochForm D k s = blochForm D k + s • freeFibreForm k := by
  ext v u
  simp only [identityBlochForm, blochForm, add_apply, principalForm_apply, smul_apply,
    freeFibreForm_apply, axialForm, sesqFromInner_apply, smul_eq_mul]
  rw [show (∑ p : Fin n × Fin n, inner ℂ (covariantDerivative k p.1 v)
      (identityMulA D s p.1 p.2 (covariantDerivative k p.2 u))) =
    (∑ p : Fin n × Fin n, inner ℂ (covariantDerivative k p.1 v)
      (D.mulA p.1 p.2 (covariantDerivative k p.2 u))) +
    s * (∑ j : Fin n, inner ℂ (covariantDerivative k j v) (covariantDerivative k j u)) from by
      simp only [identityMulA, add_apply, inner_add_right, Finset.sum_add_distrib]
      congr 1
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hterm (j : Fin n) :
          inner ℂ (covariantDerivative k i v)
            ((if i = j then s • ContinuousLinearMap.id ℂ (L2T n) else 0)
              (covariantDerivative k j u)) =
          if i = j then s * inner ℂ (covariantDerivative k i v) (covariantDerivative k i u) else 0 := by
        by_cases h : i = j
        · subst j
          simp [inner_smul_right]
        · simp [h]
      simp_rw [hterm]
      simp]
  abel

/-- The affine rescaled form, whose value at `t = 1` is the free fibre. -/
def rescaledIdentityForm (D : Coefficients n) (k : Fin n → ℝ) (t : ℂ) : Form n :=
  (1 - t) • blochForm D k + t • freeFibreForm k

@[simp]
lemma rescaledIdentityForm_at_one (D : Coefficients n) (k : Fin n → ℝ) :
    rescaledIdentityForm D k 1 = freeFibreForm k := by
  ext v u
  simp only [rescaledIdentityForm, sub_self, add_apply, smul_apply, smul_eq_mul, zero_mul, one_mul,
    zero_add]

lemma identityBlochForm_rescaling (D : Coefficients n) (k : Fin n → ℝ) (s : ℂ)
    (hs : 1 + s ≠ 0) :
    (1 - s / (1 + s)) • identityBlochForm D k s = rescaledIdentityForm D k (s / (1 + s)) := by
  have h : (1 - s / (1 + s)) * s = s / (1 + s) := by
    field_simp
    ring
  ext v u
  simp only [identityBlochForm_eq_affine, rescaledIdentityForm, add_apply, smul_apply, smul_eq_mul]
  rw [mul_add, ← mul_assoc, h]

/-- Weak energies of a form with periodic `H¹` domain and physical `L²` mass. -/
def weakEnergiesOfForm (q : Form n) : Set ℝ :=
  {E | ∃ u : H1Torus n, u ≠ 0 ∧ ∀ v : H1Torus n, q v u =
    (E : ℂ) * inner ℂ (h1TorusToL2 v) (h1TorusToL2 u)}

lemma mem_weakEnergiesOfForm_smul (q : Form n) {c E : ℝ} (hc : c ≠ 0) :
    c * E ∈ weakEnergiesOfForm ((c : ℂ) • q) ↔ E ∈ weakEnergiesOfForm q := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  change (∃ u : H1Torus n, u ≠ 0 ∧ ∀ v, ((c : ℂ) • q) v u =
    (↑(c * E) : ℂ) * inner ℂ (h1TorusToL2 v) (h1TorusToL2 u)) ↔ _
  simp only [weakEnergiesOfForm, Set.mem_ofPred_eq, smul_apply, smul_eq_mul, Complex.ofReal_mul,
    mul_assoc, mul_right_inj' hc']

lemma mem_weakEnergies_rescaledIdentityForm (D : Coefficients n) (k : Fin n → ℝ)
    (s E : ℝ) (hs : -1 < s) :
    (1 - s / (1 + s)) * E ∈ weakEnergiesOfForm (rescaledIdentityForm D k ((s / (1 + s) : ℝ) : ℂ)) ↔
      E ∈ weakEnergiesOfForm (identityBlochForm D k s) := by
  have hs' : 0 < 1 + s := by linarith
  have hsℂ : (1 : ℂ) + s ≠ 0 := by exact_mod_cast hs'.ne'
  have hc : 1 - s / (1 + s) ≠ 0 := sub_ne_zero.mpr (ne_of_gt ((div_lt_iff₀ hs').2 (by linarith)))
  have hscale := identityBlochForm_rescaling D k (s : ℂ) hsℂ
  norm_cast at hscale
  rw [← hscale]
  exact mem_weakEnergiesOfForm_smul _ hc

/-- The free diagonal as a function of its Fourier mode. -/
def freeModeEnergy (k : Fin n → ℝ) (m : Fin n → ℤ) : ℝ :=
  ∑ j : Fin n, (2 * Real.pi * (m j : ℝ) + k j) ^ 2

private def modeTest (m : Fin n → ℤ) (c : ℂ) : H1Torus n where
  coeff := lp.single 2 m c
  mem := by
    refine (hasSum_sum_of_ne_finset_zero (s := {m}) ?_).summable
    intro l hl
    have hne : l ≠ m := by simpa using hl
    rw [lp.single_apply_ne (E := fun _ : Fin n → ℤ => ℂ) 2 m c hne]
    simp

private lemma modeTest_mass (m : Fin n → ℤ) (u : H1Torus n) :
    (inner ℂ (h1TorusToL2 (modeTest m (u.coeff m))) (h1TorusToL2 u)).re = ‖u.coeff m‖ ^ 2 := by
  rw [← (fourierRepr n).inner_map_map (h1TorusToL2 (modeTest m (u.coeff m))) (h1TorusToL2 u)]
  rw [fourierRepr_h1TorusToL2, fourierRepr_h1TorusToL2, lp.inner_eq_tsum, tsum_eq_single m]
  · change (inner ℂ ((lp.single 2 m (u.coeff m) : Coeff n) m) (u.coeff m)).re = _
    rw [lp.single_apply_self, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  · intro l hl
    change inner ℂ ((lp.single 2 m (u.coeff m) : Coeff n) l) (u.coeff l) = 0
    rw [lp.single_apply_ne (E := fun _ : Fin n → ℤ => ℂ) 2 m (u.coeff m) hl, inner_zero_left]

private lemma modeTest_axial (k : Fin n → ℝ) (j : Fin n) (m : Fin n → ℤ) (u : H1Torus n) :
    (axialForm k j (modeTest m (u.coeff m)) u).re =
      (2 * Real.pi * (m j : ℝ) + k j) ^ 2 * ‖u.coeff m‖ ^ 2 := by
  have h := qAxial_re_sub_inner_eq_tsum k j 0 (modeTest m (u.coeff m)) u
  rw [zero_mul, sub_zero] at h
  rw [h, tsum_eq_single m]
  · change ((2 * Real.pi * (m j : ℝ) + k j) ^ 2 - 0) *
      (star (u.coeff m) * (lp.single 2 m (u.coeff m) : Coeff n) m).re = _
    rw [lp.single_apply_self, sub_zero, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  · intro l hl
    change ((2 * Real.pi * (l j : ℝ) + k j) ^ 2 - 0) *
      (star (u.coeff l) * (lp.single 2 m (u.coeff m) : Coeff n) l).re = 0
    rw [lp.single_apply_ne (E := fun _ : Fin n → ℤ => ℂ) 2 m (u.coeff m) hl,
      mul_zero, Complex.zero_re, mul_zero]

/-- Every free weak energy is a diagonal Fourier energy. -/
lemma free_weakEnergy_mem_mode_range (k : Fin n → ℝ) {E : ℝ}
    (hE : E ∈ weakEnergiesOfForm (freeFibreForm k)) : E ∈ range (freeModeEnergy k) := by
  obtain ⟨u, hu, hWeak⟩ := hE
  have hex : ∃ m, u.coeff m ≠ 0 := by
    by_contra! h
    apply hu
    apply H1Torus.ext
    apply Subtype.ext
    funext m
    exact h m
  obtain ⟨m, hm⟩ := hex
  have h := congrArg Complex.re (hWeak (modeTest m (u.coeff m)))
  simp only [freeFibreForm_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, modeTest_axial, modeTest_mass] at h
  rw [← Finset.sum_mul] at h
  exact ⟨m, mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)) h⟩

private lemma freeModeEnergy_zero (m : Fin n → ℤ) :
    freeModeEnergy 0 m = Real.pi ^ 2 * (4 * ∑ i : Fin n, (m i : ℝ) ^ 2) := by
  rw [freeModeEnergy, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.zero_apply, add_zero]
  ring

private lemma freeModeEnergy_axialPhase (j : Fin n) (m : Fin n → ℤ) :
    freeModeEnergy (axialPhase j) m =
      Real.pi ^ 2 * (4 * (∑ i : Fin n, (m i : ℝ) ^ 2) + 4 * (m j : ℝ) + 1) := by
  have h (i : Fin n) :
      (2 * Real.pi * (m i : ℝ) + axialPhase j i) ^ 2 =
        Real.pi ^ 2 * (4 * (m i : ℝ) ^ 2) +
        if i = j then Real.pi ^ 2 * (4 * (m j : ℝ) + 1) else 0 := by
    by_cases hij : i = j
    · subst i
      simp only [axialPhase, if_true]
      ring
    · simp only [axialPhase, hij, if_false, add_zero]
      ring
  simp_rw [freeModeEnergy, h]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- In units of `π²`, the two free mode energies are respectively
congruent to zero and one modulo four. -/
theorem freeModeEnergies_disjoint (j : Fin n) :
    Disjoint (range (freeModeEnergy (0 : Fin n → ℝ))) (range (freeModeEnergy (axialPhase j))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  rw [freeModeEnergy_axialPhase, freeModeEnergy_zero] at hv
  have h := mul_left_cancel₀ (pow_ne_zero 2 Real.pi_ne_zero) hv
  have hint : 4 * (∑ i : Fin n, (v i) ^ 2) + 4 * v j + 1 =
      4 * (∑ i : Fin n, (u i) ^ 2) := by exact_mod_cast h
  omega

/-- The free endpoint has disjoint weak eigenvalue sets at the two phases. -/
theorem freeWeakEnergies_disjoint (j : Fin n) :
    Disjoint (weakEnergiesOfForm (freeFibreForm (0 : Fin n → ℝ)))
      (weakEnergiesOfForm (freeFibreForm (axialPhase j))) :=
  (freeModeEnergies_disjoint j).mono
    (fun _ h => free_weakEnergy_mem_mode_range 0 h)
    (fun _ h => free_weakEnergy_mem_mode_range (axialPhase j) h)

end FlatBands.TorusFibre
