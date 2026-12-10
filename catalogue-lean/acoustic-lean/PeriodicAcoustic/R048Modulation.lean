import PeriodicAcoustic.Class49RawSignPhysicalRows
import PeriodicAcoustic.Class38LayeredPhysicalCross
import PeriodicAcoustic.ComplexExteriorBounds

/-! The leading homogeneous form under transverse Fourier modulation. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.PassiveJet

open Class49

attribute [local instance] circleHaarMeasureSpace

private theorem graph_eq_of_coeff {v u : formGraph 0}
    (h : ∀ n, mFourierCoeff (formGraphValue 0 v) n = mFourierCoeff (formGraphValue 0 u) n) : v = u := by
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub, sub_eq_zero]
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

theorem rawSignGraph_character_transverse (q : Index) (hq : q 0 = 0) (s : ℝ) (u : formGraph 0) :
    rawSignGraph s (characterGraphMul 0 q u) = characterGraphMul 0 q (rawSignGraph s u) := by
  apply graph_eq_of_coeff
  intro n
  simp only [rawSignGraph_coeff, characterGraphMul_value, characterL2Mul_coeff, Pi.sub_apply, hq, sub_zero]

private theorem character_pair_field (A : Field) (hA : BoundedField A) (i j : Fin 3)
    (r : Index) (v u : CellL2) :
    inner ℂ (characterL2Mul r v) (fieldEntryCLM A hA i j (characterL2Mul r u)) =
      inner ℂ v (fieldEntryCLM A hA i j u) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fieldEntryCLM_ae A hA i j (characterL2Mul r u), fieldEntryCLM_ae A hA i j u,
    characterL2Mul_ae r v, characterL2Mul_ae r u] with x h₁ h₂ hv hu
  rw [h₁, h₂, hv, hu]
  simp only [RCLike.inner_apply, map_mul, ← mFourier_neg]
  have hχ : mFourier (-r) x * mFourier r x = 1 := by
    rw [← mFourier_add, neg_add_cancel, mFourier_zero]
    rfl
  calc
    _ = (mFourier (-r) x * mFourier r x) * (conj (v x) * ((A x i j : ℂ) * u x)) := by ring
    _ = _ := by rw [hχ, one_mul]; ring

private theorem character_pair_value (r : Index) (v u : CellL2) :
    inner ℂ (characterL2Mul r v) (characterL2Mul r u) = inner ℂ v u := by
  rw [Class38.characterL2Mul_inner_move]
  congr 1
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr, characterL2Mul_coeff, sub_neg_eq_add, add_sub_cancel_right]

def modeMomentum (q : Index) (i : Fin 3) : ℝ := 2 * Real.pi * q i

/-- Character multiplication implements a real shift of the entire physical
complex weak form, for arbitrary real coefficient fields. -/
theorem complexFormPencil_character_pair (A : Field) (hA : BoundedField A) (E : ℝ)
    (z : Fin 3 → ℂ) (q : Index) (v u : formGraph 0) :
    inner ℂ (characterGraphMul 0 q v) (complexFormPencil A hA E z (characterGraphMul 0 q u)) =
      inner ℂ v (complexFormPencil A hA E (fun i => z i + (modeMomentum q i : ℂ)) u) := by
  rw [inner_complexFormPencil, inner_complexFormPencil]
  simp only [characterGraphMul_value, character_pair_value]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hShift (w : formGraph 0) (l : Fin 3) (p : ℂ) :
      formGraphGrad 0 l (characterGraphMul 0 q w) + p • characterL2Mul q (formGraphValue 0 w) =
        characterL2Mul q (formGraphGrad 0 l w + (p + (modeMomentum q l : ℂ)) • formGraphValue 0 w) := by
    simp only [characterGraphMul_grad, add_smul, map_add, map_smul, modeMomentum]
    abel
  rw [hShift, hShift, character_pair_field]
  simp only [map_add, Complex.conj_ofReal]

private theorem inner_even_entry (M : CellL2 →L[ℂ] CellL2) (x y f g : CellL2) (a b : ℝ) :
    inner ℂ (x + (a : ℂ) • f) (M (y + (b : ℂ) • g)) +
      inner ℂ (x + ((-a : ℝ) : ℂ) • f) (M (y + ((-b : ℝ) : ℂ) • g)) =
      2 * inner ℂ x (M y) + 2 * ((a * b : ℝ) : ℂ) * inner ℂ f (M g) := by
  simp only [map_add, map_neg, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

private theorem neg_shift_im_sum (A : Field) (hA : BoundedField A) (E : ℝ) (z : Fin 3 → ℂ)
    (d : Fin 3 → ℝ) (v u : formGraph 0) :
    (inner ℂ v (complexFormPencil A hA E (fun i => z i + (d i : ℂ)) u)).im +
      (inner ℂ v (complexFormPencil A hA E (fun i => z i - (d i : ℂ)) u)).im =
      2 * (inner ℂ v (complexFormPencil A hA E z u)).im +
        2 * ((∑ i, ∑ j, ((d i * d j : ℝ) : ℂ) *
          inner ℂ (formGraphValue 0 v) (fieldEntryCLM A hA i j (formGraphValue 0 u)))).im := by
  let F (i : Fin 3) := formGraphGrad 0 i v + conj (z i) • formGraphValue 0 v
  let G (j : Fin 3) := formGraphGrad 0 j u + (z j) • formGraphValue 0 u
  let M := fieldEntryCLM A hA
  let U := formGraphValue 0 u
  let V := formGraphValue 0 v
  let H₁ (i j : Fin 3) := inner ℂ (F i + (d i : ℂ) • V) (M i j (G j + (d j : ℂ) • U))
  let H₂ (i j : Fin 3) := inner ℂ (F i + ((-d i : ℝ) : ℂ) • V) (M i j (G j + ((-d j : ℝ) : ℂ) • U))
  let H₀ (i j : Fin 3) := inner ℂ (F i) (M i j (G j))
  let L (i j : Fin 3) := ((d i * d j : ℝ) : ℂ) * inner ℂ V (M i j U)
  have he (i j : Fin 3) : H₁ i j + H₂ i j = 2 * H₀ i j + 2 * L i j := by
    dsimp only [H₁, H₂, H₀, L]
    rw [inner_even_entry, mul_assoc]
  have hSum : (∑ i, ∑ j, H₁ i j) + (∑ i, ∑ j, H₂ i j) =
      2 * (∑ i, ∑ j, H₀ i j) + 2 * (∑ i, ∑ j, L i j) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum, he]
  let mass := (E : ℂ) * inner ℂ V U
  rw [inner_complexFormPencil, inner_complexFormPencil, inner_complexFormPencil]
  have hForm : ((∑ i, ∑ j, H₁ i j) - mass) + ((∑ i, ∑ j, H₂ i j) - mass) =
      2 * ((∑ i, ∑ j, H₀ i j) - mass) + 2 * (∑ i, ∑ j, L i j) := by
    linear_combination hSum
  have hIm := congrArg Complex.im hForm
  simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero] at hIm
  simpa only [F, G, M, U, V, H₁, H₂, H₀, L, mass, map_add, map_neg, Complex.ofReal_neg,
    Complex.conj_ofReal, add_smul, ← add_assoc, sub_eq_add_neg] using hIm

/-- Positivity on every integral transverse modulation implies positivity of
the selected signed leading homogeneous form on the unmodulated trial. -/
theorem signed_principal_nonneg_of_character_trials
    (A : Field) (hA : BoundedField A) (E s : ℝ) (z : Fin 3 → ℂ)
    (q : Index) (hq : q 0 = 0) (u : formGraph 0)
    (hPos : ∀ r : Index, r 0 = 0 →
      0 ≤ (inner ℂ (rawSignGraph s (characterGraphMul 0 r u))
        (complexFormPencil A hA E z (characterGraphMul 0 r u))).im) :
    0 ≤ ((∑ i, ∑ j, ((modeMomentum q i * modeMomentum q j : ℝ) : ℂ) *
      inner ℂ (formGraphValue 0 (rawSignGraph s u)) (fieldEntryCLM A hA i j (formGraphValue 0 u)))).im := by
  let v := rawSignGraph s u
  let a : ℝ := ((∑ i, ∑ j, ((modeMomentum q i * modeMomentum q j : ℝ) : ℂ) *
    inner ℂ (formGraphValue 0 v) (fieldEntryCLM A hA i j (formGraphValue 0 u)))).im
  let b : ℝ := (inner ℂ v (complexFormPencil A hA E z u)).im
  change 0 ≤ a
  by_contra! hn
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (b / (-a)))
  have h1 : 1 < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hb : b < (N : ℝ) * (-a) := (div_lt_iff₀ (neg_pos.mpr hn)).mp ((le_max_right _ _).trans_lt hN)
  have hN2 : (N : ℝ) ≤ (N : ℝ)^2 := by nlinarith
  have hneg := lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right hN2 (neg_nonneg.mpr hn.le))
  let r : Index := (N : ℤ) • q
  have hr : r 0 = 0 := by simp [r, hq]
  have hr' : (-r) 0 = 0 := by simp [hr]
  have hP := hPos r hr
  have hM := hPos (-r) hr'
  rw [rawSignGraph_character_transverse _ hr, complexFormPencil_character_pair] at hP
  rw [rawSignGraph_character_transverse _ hr', complexFormPencil_character_pair] at hM
  have hScale (i : Fin 3) : modeMomentum r i = (N : ℝ) * modeMomentum q i := by
    simp only [r, modeMomentum, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    ring
  have hNeg (i : Fin 3) : modeMomentum (-r) i = -modeMomentum r i := by simp [modeMomentum]
  simp only [hNeg, Complex.ofReal_neg, ← sub_eq_add_neg] at hM
  have he := neg_shift_im_sum A hA E z (modeMomentum r) v u
  have ha' : ((∑ i, ∑ j, ((modeMomentum r i * modeMomentum r j : ℝ) : ℂ) *
      inner ℂ (formGraphValue 0 v) (fieldEntryCLM A hA i j (formGraphValue 0 u)))).im = (N : ℝ)^2 * a := by
    rw [show (∑ i, ∑ j, ((modeMomentum r i * modeMomentum r j : ℝ) : ℂ) *
        inner ℂ (formGraphValue 0 v) (fieldEntryCLM A hA i j (formGraphValue 0 u))) =
        (((N : ℝ)^2 : ℝ) : ℂ) * (∑ i, ∑ j, ((modeMomentum q i * modeMomentum q j : ℝ) : ℂ) *
          inner ℂ (formGraphValue 0 v) (fieldEntryCLM A hA i j (formGraphValue 0 u))) from ?_]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, a]
    · simp only [Finset.mul_sum, hScale, Complex.ofReal_mul, Complex.ofReal_pow]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  rw [ha'] at he
  change _ = 2 * b + _ at he
  have hnon := add_nonneg hP hM
  linarith only [he, hnon, hneg]

end PeriodicAcoustic.PassiveJet

