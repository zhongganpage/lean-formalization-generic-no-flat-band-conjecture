import PeriodicAcoustic.Class52PhysicalSquares
import PeriodicAcoustic.EtaAngularCorner
import PeriodicAcoustic.AffineRellichInputs

/-! The normalized positive-square decomposition of the Class 227 comparison
forms on the physical weak graph. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Inertia.R159

open Class49 Class52
attribute [local instance] circleHaarMeasureSpace

open private mulTwo mulTwo_sq_ae from PeriodicAcoustic.EtaCorner
open private axial_integral_eq_stencilOperators from PeriodicAcoustic.Class52PhysicalSquares

def angularAxialStep : Index := Class49.g 1 0 0

def angularCornerSquare (j : Fin 3) (r : Index) : ℝ :=
  (2 * (r j : ℝ) + 1)^2

def angularCornerMin (r : Index) : ℝ :=
  min (angularCornerSquare 1 r) (angularCornerSquare 2 r)

def angularCornerDifference (r : Index) : ℝ :=
  angularCornerSquare 1 r - angularCornerSquare 2 r

def angularSign (r : Index) : ℝ :=
  if 0 ≤ angularCornerDifference r then 1 else -1

def angularPair (ε : ℝ) (f : CellL2) (r : Index) : ℂ :=
  mFourierCoeff f r + (ε * angularSign r : ℝ) * mFourierCoeff f (r - angularAxialStep)

private theorem weighted_endpoint_integral (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (f : CellL2) :
    (∫ x : Cell, (1 + ε * Class49.cosine angularAxialStep x) * ‖f x‖^2) =
      (1/2 : ℝ) * ‖f + (ε : ℂ) • characterL2Mul angularAxialStep f‖^2 := by
  have hSq : ε^2 = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hform := mulTwo_sq_ae angularAxialStep 1 ε f
  have h' : (fun x : Cell => ‖(f + (ε : ℂ) • characterL2Mul angularAxialStep f : CellL2) x‖^2) =ᵐ[volume]
      fun x => 2 * ((1 + ε * Class49.cosine angularAxialStep x) * ‖f x‖^2) := by
    filter_upwards [hform] with x hx
    simp only [mulTwo, Complex.ofReal_one, one_smul, one_pow, hSq] at hx
    rw [hx]
    ring
  have hn := (mass_fourierCoeff (f + (ε : ℂ) • characterL2Mul angularAxialStep f)).symm.trans
    (mass_eq_norm _)
  rw [integral_congr_ae h', integral_const_mul] at hn
  linarith only [hn]

private theorem eta_pairing_diagonal (ε : ℝ) (x : Cell) (v : Fin 3 → ℂ) :
    (pairing (etaField ε) x v v).re =
      Class49.alpha x * ‖v 0‖^2 +
        (1 + ε * Class49.cosine angularAxialStep x) * ‖v 1‖^2 +
        (1 + (-ε) * Class49.cosine angularAxialStep x) * ‖v 2‖^2 := by
  have ht (a : ℝ) (z : ℂ) : ((a : ℂ) * inner ℂ z z).re = a * ‖z‖^2 := by
    simp [Complex.mul_re, ← Complex.ofReal_pow]
  simp only [pairing, Fin.sum_univ_three, Complex.add_re, ht]
  norm_num [angularAxialStep, etaField, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]
  ring_nf
  simp

theorem eta_endpoint_weakForm_eq_stencilOperators {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {k : Phase} (u : FormVector k) :
    (weakForm (etaField ε) u u).re =
      (1/50 : ℝ) * ‖u.grad 0‖^2 +
      (1/2 : ℝ) * ‖u.grad 1 + (ε : ℂ) • characterL2Mul angularAxialStep (u.grad 1)‖^2 +
      (1/2 : ℝ) * ‖u.grad 2 + ((-ε : ℝ) : ℂ) • characterL2Mul angularAxialStep (u.grad 2)‖^2 +
        ∑ j : Fin 5, ((squareWeightNumerator j : ℝ)/200) *
          ‖stencilOperator (squareStencil j) (u.grad 0)‖^2 := by
  obtain ⟨B,hB⟩ := (etaField_bounded ε).bound
  have hi (j : Fin 3) : Integrable (fun x => etaField ε x j j * ‖u.grad j x‖^2) :=
    ((Lp.memLp (u.grad j)).integrable_norm_pow (by decide : 2 ≠ 0)).bdd_mul
      ((etaField_bounded ε).measurable j j) (hB j j)
  have h0 : Integrable (fun x => Class49.alpha x * ‖u.grad 0 x‖^2) := by
    simpa only [etaField, ite_true] using hi 0
  have h1 : Integrable (fun x =>
      (1 + ε * Class49.cosine angularAxialStep x) * ‖u.grad 1 x‖^2) := by
    simpa [etaField, angularAxialStep] using hi 1
  have h2 : Integrable (fun x =>
      (1 + (-ε) * Class49.cosine angularAxialStep x) * ‖u.grad 2 x‖^2) := by
    simpa [etaField, angularAxialStep, sub_eq_add_neg, neg_mul] using hi 2
  have hp : Integrable (fun x => pairing (etaField ε) x (fun i => u.grad i x) (fun i => u.grad i x)) := by
    apply integrable_finsetSum _; intro i _
    apply integrable_finsetSum _; intro j _
    exact (L2.integrable_inner (𝕜 := ℂ) (u.grad i) (u.grad j)).bdd_mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable ((etaField_bounded ε).measurable i j))
      (by simpa using hB i j)
  have hneg : -ε = 1 ∨ -ε = -1 := by rcases hε with h | h <;> simp [h]
  unfold weakForm
  rw [← RCLike.re_eq_complex_re, ← integral_re hp]
  simp only [RCLike.re_eq_complex_re, eta_pairing_diagonal]
  rw [integral_add (f := fun x => Class49.alpha x * ‖u.grad 0 x‖^2 +
      (1 + ε * Class49.cosine angularAxialStep x) * ‖u.grad 1 x‖^2) (h0.add h1) h2,
    integral_add h0 h1,
    axial_integral_eq_stencilOperators,
    weighted_endpoint_integral ε hε, weighted_endpoint_integral (-ε) hneg]
  ring

private theorem angularCornerSquare_shift (j : Fin 3) (hj : j ≠ 0) (r : Index) :
    angularCornerSquare j (r - angularAxialStep) = angularCornerSquare j r := by
  fin_cases j <;> simp_all [angularCornerSquare, angularAxialStep, Class49.g]

private theorem endpointGrad_coeff (j : Fin 3) (hj : j ≠ 0) (ε : ℝ)
    (u : FormVector (etaAngularCornerPhase 0)) (r : Index) :
    mFourierCoeff (u.grad j + (ε : ℂ) • characterL2Mul angularAxialStep (u.grad j)) r =
      ((Real.pi * (2 * (r j : ℝ) + 1) : ℝ) : ℂ) *
        (mFourierCoeff u.val r + (ε : ℂ) * mFourierCoeff u.val (r - angularAxialStep)) := by
  rw [← coefficientCLM_apply]
  simp only [map_add, map_smul, smul_eq_mul, coefficientCLM_apply, characterL2Mul_coeff, u.grad_coeff]
  have hshift : (r - angularAxialStep) j = r j := by
    fin_cases j <;> simp_all [angularAxialStep, Class49.g]
  have hk : etaAngularCornerPhase 0 j = Real.pi := by
    fin_cases j <;> simp_all [etaAngularCornerPhase]
  simp only [momentum, hshift, hk]
  push_cast
  ring

theorem endpointGrad_hasSum (j : Fin 3) (hj : j ≠ 0) (ε : ℝ)
    (u : FormVector (etaAngularCornerPhase 0)) :
    HasSum (fun r => (Real.pi^2 / 2) * angularCornerSquare j r *
      ‖mFourierCoeff u.val r + (ε : ℂ) * mFourierCoeff u.val (r - angularAxialStep)‖^2)
      ((1/2 : ℝ) * ‖u.grad j + (ε : ℂ) • characterL2Mul angularAxialStep (u.grad j)‖^2) := by
  refine ((Class49.Transverse.sq_sum
    (u.grad j + (ε : ℂ) • characterL2Mul angularAxialStep (u.grad j))).mul_left (1/2 : ℝ)).congr_fun ?_
  intro r
  rw [endpointGrad_coeff j hj ε u r]
  simp only [angularCornerSquare, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- The exact row identity behind the literal unscaled angular form.
After summing in the axial label, the two terms with the minimum give
the diagonal constant `2 * min(Qx,Qz)`. -/
theorem angularEndpoint_rowIdentity {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (r : Index) (a b : ℂ) :
    (angularCornerSquare 1 r * ‖a + (ε : ℂ) * b‖^2 +
      angularCornerSquare 2 r * ‖a - (ε : ℂ) * b‖^2) / 2 =
      angularCornerMin r * (‖a‖^2 + ‖b‖^2) +
        |angularCornerDifference r| / 2 * ‖a + ((ε * angularSign r : ℝ) : ℂ) * b‖^2 := by
  rcases hε with h | h <;> subst ε <;>
    by_cases hs : angularCornerSquare 2 r ≤ angularCornerSquare 1 r
  all_goals
    have hd : 0 ≤ angularCornerDifference r ↔ angularCornerSquare 2 r ≤ angularCornerSquare 1 r := by
      exact sub_nonneg
    simp only [angularCornerMin, angularSign, hd, hs, reduceIte,
      Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    first
    | rw [min_eq_right hs, abs_of_nonneg (hd.mpr hs)]
    | rw [min_eq_left (le_of_not_ge hs),
        abs_of_nonpos (show angularCornerDifference r ≤ 0 from sub_nonpos.mpr (le_of_not_ge hs))]
    unfold angularCornerDifference
    ring

def angularDiagonalTerm (f : CellL2) (r : Index) : ℝ :=
  Real.pi^2 * angularCornerMin r * ‖mFourierCoeff f r‖^2

def angularSquareTerm (ε : ℝ) (f : CellL2) (r : Index) : ℝ :=
  Real.pi^2 * (|angularCornerDifference r|/2) * ‖angularPair ε f r‖^2

private theorem angularDiagonalTerm_nonneg (f : CellL2) (r : Index) :
    0 ≤ angularDiagonalTerm f r := by
  have h : 0 ≤ angularCornerMin r := le_min (sq_nonneg _) (sq_nonneg _)
  unfold angularDiagonalTerm
  positivity

private theorem summable_angularDiagonalTerm (u : FormVector (etaAngularCornerPhase 0)) :
    Summable (angularDiagonalTerm u.val) := by
  apply (Class49.Transverse.sq_sum (u.grad 1)).summable.of_nonneg_of_le
    (angularDiagonalTerm_nonneg u.val)
  intro r
  rw [u.grad_coeff]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold angularDiagonalTerm
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ Real.pi^2 * angularCornerSquare 1 r :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
    _ = _ := by simp only [angularCornerSquare, momentum, etaAngularCornerPhase,
      Matrix.cons_val_one, Matrix.cons_val_zero]; ring

private theorem angularDiagonalTerm_shifted_hasSum (u : FormVector (etaAngularCornerPhase 0)) :
    HasSum (fun r : Index => Real.pi^2 * angularCornerMin r *
      ‖mFourierCoeff u.val (r-angularAxialStep)‖^2) (∑' r, angularDiagonalTerm u.val r) := by
  apply ((Equiv.subRight angularAxialStep).hasSum_iff.mpr (summable_angularDiagonalTerm u).hasSum).congr_fun
  intro r
  simp only [Function.comp_apply, Equiv.subRight_apply, angularDiagonalTerm, angularCornerMin,
    angularCornerSquare_shift 1 (by decide), angularCornerSquare_shift 2 (by decide)]

private theorem angularEndpoint_sum {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (u : FormVector (etaAngularCornerPhase 0)) :
    HasSum (angularSquareTerm ε u.val)
      ((1/2 : ℝ) * ‖u.grad 1 + (ε : ℂ) • characterL2Mul angularAxialStep (u.grad 1)‖^2 +
       (1/2 : ℝ) * ‖u.grad 2 + ((-ε : ℝ) : ℂ) • characterL2Mul angularAxialStep (u.grad 2)‖^2 -
       ((∑' r, angularDiagonalTerm u.val r) + (∑' r, angularDiagonalTerm u.val r))) := by
  have htotal := (endpointGrad_hasSum 1 (by decide) ε u).add (endpointGrad_hasSum 2 (by decide) (-ε) u)
  have hdiag := (summable_angularDiagonalTerm u).hasSum.add (angularDiagonalTerm_shifted_hasSum u)
  apply (htotal.sub hdiag).congr_fun
  intro r
  have h := congrArg (Real.pi^2 * ·)
    (angularEndpoint_rowIdentity hε r (mFourierCoeff u.val r)
      (mFourierCoeff u.val (r-angularAxialStep)))
  simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h ⊢
  unfold angularSquareTerm angularDiagonalTerm angularPair
  simp only [Complex.ofReal_mul] at h ⊢
  linear_combination -h

private theorem endpointAxial_hasSum (u : FormVector (etaAngularCornerPhase 0)) :
    HasSum (fun r : Index => Real.pi^2 * ((2/25) * (r 0 : ℝ)^2) * ‖mFourierCoeff u.val r‖^2)
      ((1/50 : ℝ) * ‖u.grad 0‖^2) := by
  apply ((Class49.Transverse.sq_sum (u.grad 0)).mul_left (1/50 : ℝ)).congr_fun
  intro r
  rw [u.grad_coeff]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, momentum,
    etaAngularCornerPhase, Matrix.cons_val_zero, add_zero]
  ring

def endpointDiagonalTerm (f : CellL2) (r : Index) : ℝ :=
  Real.pi^2 * ((2/25) * (r 0 : ℝ)^2 + 2 * angularCornerMin r) *
    ‖mFourierCoeff f r‖^2

theorem endpointDiagonalTerm_hasSum (u : FormVector (etaAngularCornerPhase 0)) :
    HasSum (endpointDiagonalTerm u.val)
      ((1/50 : ℝ) * ‖u.grad 0‖^2 + 2 * (∑' r, angularDiagonalTerm u.val r)) := by
  apply ((endpointAxial_hasSum u).add ((summable_angularDiagonalTerm u).hasSum.mul_left 2)).congr_fun
  intro r
  unfold endpointDiagonalTerm angularDiagonalTerm
  ring

/-- The exact diagonal, angular pair squares, and five axial stencil
families on the whole physical graph at either amplitude endpoint. -/
theorem eta_endpoint_weakForm_eq_fourierSquares {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (u : FormVector (etaAngularCornerPhase 0)) :
    (weakForm (etaField ε) u u).re =
      (∑' r, endpointDiagonalTerm u.val r) + (∑' r, angularSquareTerm ε u.val r) +
        ∑ j : Fin 5, ∑' r, Real.pi^2 * ((squareWeightNumerator j : ℝ)/50) *
          ‖normalizedStencilOutput (squareStencil j) u.val r‖^2 := by
  rw [eta_endpoint_weakForm_eq_stencilOperators hε u, (endpointDiagonalTerm_hasSum u).tsum_eq,
    (angularEndpoint_sum hε u).tsum_eq]
  have hst : (∑ j : Fin 5, ∑' r, Real.pi^2 * ((squareWeightNumerator j : ℝ)/50) *
        ‖normalizedStencilOutput (squareStencil j) u.val r‖^2) =
        ∑ j : Fin 5, ((squareWeightNumerator j : ℝ)/200) *
          ‖stencilOperator (squareStencil j) (u.grad 0)‖^2 :=
    Finset.sum_congr rfl fun j _ =>
      (stencilOutput_weighted_hasSum j _ (by simp [etaAngularCornerPhase]) u).tsum_eq
  rw [hst]
  ring

private theorem angularSquareTerm_nonneg (ε : ℝ) (f : CellL2) (r : Index) :
    0 ≤ angularSquareTerm ε f r := by
  unfold angularSquareTerm
  positivity

private theorem sum_and_exterior_le_tsum {ι : Type*} {f : ι → ℝ}
    (hf : Summable f) (hn : ∀ i, 0 ≤ f i) (P : Finset ι) (H : Set ι)
    (hPH : Disjoint (↑P : Set ι) H) :
    (∑ i ∈ P, f i) + (∑' i : H, f i) ≤ ∑' i, f i := by
  classical
  have hp' : (∑ i ∈ P, f i) = ∑' i : ι, (↑P : Set ι).indicator f i :=
    (P.tsum_subtype f).symm.trans (tsum_subtype (↑P : Set ι) f)
  rw [hp', tsum_subtype H,
    ← (hf.indicator (↑P : Set ι)).tsum_add (hf.indicator H)]
  apply Summable.tsum_le_tsum _ ((hf.indicator (↑P : Set ι)).add (hf.indicator H)) hf
  intro i
  by_cases hp : i ∈ (↑P : Set ι) <;> by_cases hh : i ∈ H
  · exact (Set.disjoint_left.mp hPH hp hh).elim
  · simp [Set.indicator_of_mem hp, Set.indicator_of_notMem hh]
  · simp [Set.indicator_of_notMem hp, Set.indicator_of_mem hh]
  · simpa [Set.indicator_of_notMem hp, Set.indicator_of_notMem hh] using hn i

/-- Finite and exterior angular squares can both be kept when their
output indices are disjoint. The axial cut checks only differentiated
inputs, so zero axial frequencies never cause a square to be dropped. -/
theorem retained_eta_endpoint_fourierSquares_le {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (u : FormVector (etaAngularCornerPhase 0))
    (F P : Finset Index) (H : Set Index) (hPH : Disjoint (↑P : Set Index) H)
    (O : Fin 5 → Finset Index)
    (hO : ∀ j r, r ∈ O j → retainStencilOutput (squareStencil j) F r) :
    (∑' r, endpointDiagonalTerm u.val r) +
      ((∑ r ∈ P, angularSquareTerm ε u.val r) +
        (∑' r : H, angularSquareTerm ε u.val r)) +
      (∑ j : Fin 5, ∑ r ∈ O j, Real.pi^2 * ((squareWeightNumerator j : ℝ)/50) *
         ‖restrictedNormalizedStencilOutput (squareStencil j) F u.val r‖^2) ≤
      (weakForm (etaField ε) u u).re := by
  rw [eta_endpoint_weakForm_eq_fourierSquares hε u]
  apply add_le_add
  · exact add_le_add_right (sum_and_exterior_le_tsum (angularEndpoint_sum hε u).summable
      (angularSquareTerm_nonneg ε u.val) P H hPH) _
  · apply Finset.sum_le_sum
    intro j _
    have hjs := (stencilOutput_weighted_hasSum j _ (by simp [etaAngularCornerPhase]) u).summable
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun r hr => ?_)))
      (hjs.sum_le_tsum _ (fun r _ => by positivity))
    rw [normalizedStencilOutput_eq_restricted _ _ _ _ (hO j r hr)]

/-- The physical quadratic form is the exact convex combination of the
two signed endpoint forms when the amplitude lies in the elliptic interval. -/
theorem eta_weakForm_endpoint_interpolation (ε : ℝ) {k : Phase} (u : FormVector k) :
    (weakForm (etaField ε) u u).re =
      ((1+ε)/2) * (weakForm (etaField 1) u u).re +
      ((1-ε)/2) * (weakForm (etaField (-1)) u u).re := by
  let B := affineField (etaField 1) (etaField (-1)) (-1)
  have hB := affineField_bounded (etaField 1) (etaField (-1))
    (etaField_bounded 1) (etaField_bounded (-1)) (-1)
  change BoundedField B at hB
  have hfield : etaField ε = affineField (etaField (-1)) B ((1+ε)/2) := by
    funext x i j
    by_cases hij : i = j
    · subst j
      fin_cases i <;> norm_num [B, affineField, etaField] <;> ring
    · simp [B, affineField, etaField, hij]
  rw [hfield, affineField_weakForm _ _ (etaField_bounded (-1)) hB]
  have h := affineField_weakForm (etaField 1) (etaField (-1))
    (etaField_bounded 1) (etaField_bounded (-1)) u u (-1)
  change weakForm B u u = _ at h
  rw [h]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem eta_weakForm_lower_of_endpoint_lowers {ε L : ℝ} (hε : |ε| ≤ 1)
    {k : Phase} (u : FormVector k)
    (hp : L ≤ (weakForm (etaField 1) u u).re)
    (hm : L ≤ (weakForm (etaField (-1)) u u).re) :
    L ≤ (weakForm (etaField ε) u u).re := by
  obtain ⟨hl,hu⟩ := abs_le.mp hε
  rw [eta_weakForm_endpoint_interpolation]
  nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ (1+ε)/2 by linarith),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ (1-ε)/2 by linarith)]

private theorem angularCornerSquare_one_le (j : Fin 3) (r : Index) :
    1 ≤ angularCornerSquare j r := by
  have h : (1 : ℤ) ≤ (2*r j+1)^2 := by
    have hpos := sq_pos_of_ne_zero (show 2*r j+1 ≠ 0 by omega)
    omega
  unfold angularCornerSquare
  exact_mod_cast h

theorem class227_axial_exterior_margin (r : Index) (ht : 8 ≤ |r 0|) :
    (104/25 : ℝ) < (2/25) * (r 0 : ℝ)^2 + 2 * angularCornerMin r := by
  have ha : (8 : ℝ) ≤ |(r 0 : ℝ)| := by exact_mod_cast ht
  have hs : (64 : ℝ) ≤ (r 0 : ℝ)^2 := by nlinarith only [ha, abs_nonneg (r 0 : ℝ), sq_abs (r 0 : ℝ)]
  have hm : 1 ≤ angularCornerMin r :=
    le_min (angularCornerSquare_one_le 1 r) (angularCornerSquare_one_le 2 r)
  linarith only [hs, hm]

theorem class227_angular_exterior_reserve (r : Index)
    (h : r 1 < -5 ∨ 4 < r 1 ∨ r 2 < -5 ∨ 4 < r 2) :
    120 ≤ max (angularCornerSquare 1 r) (angularCornerSquare 2 r) - 1 := by
  have hlarge (j : Fin 3) (hj : r j < -5 ∨ 4 < r j) :
      121 ≤ angularCornerSquare j r := by
    unfold angularCornerSquare
    rcases hj with hl | hr
    · have hv : 2 * (r j : ℝ) + 1 ≤ -11 := by
        exact_mod_cast (show 2 * r j + 1 ≤ -11 by omega)
      nlinarith only [hv, sq_nonneg ((2 * (r j : ℝ) + 1) + 11)]
    · have hv : 11 ≤ 2 * (r j : ℝ) + 1 := by
        exact_mod_cast (show 11 ≤ 2 * r j + 1 by omega)
      nlinarith only [hv, sq_nonneg ((2 * (r j : ℝ) + 1) - 11)]
  have hmax : 121 ≤ max (angularCornerSquare 1 r) (angularCornerSquare 2 r) := by
    obtain h | h | h | h := h
    · exact (hlarge 1 (Or.inl h)).trans (le_max_left _ _)
    · exact (hlarge 1 (Or.inr h)).trans (le_max_left _ _)
    · exact (hlarge 2 (Or.inl h)).trans (le_max_right _ _)
    · exact (hlarge 2 (Or.inr h)).trans (le_max_right _ _)
  linarith only [hmax]

end PeriodicAcoustic.Inertia.R159
