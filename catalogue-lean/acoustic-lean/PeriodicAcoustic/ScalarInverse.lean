import PeriodicAcoustic.ScalarLeibniz
import PeriodicAcoustic.CoerciveInverse
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Strictly accretive Fourier polynomials act invertibly on the full form
domain. A weighted graph inner product absorbs the differentiated multiplier. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- A pointwise lower bound on the real part gives the same L² form bound. -/
theorem fourierScalarL2Mul_coercive (S : Finset Index) (b : Index → ℂ) {m : ℝ}
    (hf : ∀ x : Cell, m ≤ (∑ r ∈ S, b r * mFourier r x).re) :
    ComplexCoercive (H := CellL2) (fourierScalarL2Mul S b) m := by
  intro u
  let F := fourierScalarL2Mul S b
  have hnorm : ‖u‖^2 = ∫ x, ‖u x‖^2 :=
    (mass_eq_norm u).symm.trans (mass_fourierCoeff u)
  rw [hnorm, ← integral_const_mul, L2.inner_def]
  change _ ≤ RCLike.re (∫ x, inner ℂ (u x) (F u x))
  rw [← integral_re (L2.integrable_inner u (F u))]
  apply integral_mono_ae (((Lp.memLp u).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul m)
    (L2.integrable_inner u (F u)).re
  filter_upwards [fourierScalarL2Mul_ae S b u] with x hx
  change _ ≤ (inner ℂ (u x) (fourierScalarL2Mul S b u x)).re
  rw [hx]
  let z := ∑ r ∈ S, b r * mFourier r x
  change _ ≤ (inner ℂ (u x) (z • u x)).re
  rw [inner_smul_right (u x) (u x) z, inner_self_eq_norm_sq_to_K]
  have hz : m ≤ z.re := hf x
  simpa [Complex.mul_re, ← Complex.ofReal_pow] using mul_le_mul_of_nonneg_right hz (sq_nonneg ‖u x‖)

private theorem graph_inner_coords (k : Phase) (x y : formGraph k) :
    inner ℂ x y = inner ℂ (formGraphValue k x) (formGraphValue k y) +
      ∑ j, inner ℂ (formGraphGrad k j x) (formGraphGrad k j y) := by
  change inner ℂ x.1 y.1 = _
  rw [PiLp.inner_apply, Fintype.sum_option]
  rfl

private theorem commutator_cost {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : H →L[ℂ] H) (g v : H) (m : ℝ) (hm : 0 < m) :
    m/2 * ‖g‖^2 ≤ m * ‖g‖^2 + (inner ℂ g (D v)).re + (‖D‖^2/m)*‖v‖^2 := by
  have hpair : -(‖g‖ * (‖D‖ * ‖v‖)) ≤ (inner ℂ g (D v)).re := by
    apply (neg_le_neg (mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg g))).trans
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))).1
  apply le_of_mul_le_mul_left _ hm
  have hc : m * (‖D‖^2 / m * ‖v‖^2) = ‖D‖^2 * ‖v‖^2 := by field_simp
  rw [mul_add, hc]
  nlinarith only [mul_le_mul_of_nonneg_left hpair hm.le,
    sq_nonneg (m*‖g‖-‖D‖*‖v‖), sq_nonneg (‖D‖*‖v‖)]

private def weightOp {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (L : H →L[ℂ] V) (q : ℝ) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H + (q : ℂ) • L.adjoint.comp L

private theorem weighted_inner {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (L : H →L[ℂ] V) (q : ℝ) (x y : H) :
    (inner ℂ x (weightOp L q y)).re = (inner ℂ x y).re + q*(inner ℂ (L x) (L y)).re := by
  simp only [weightOp, add_apply, ContinuousLinearMap.id_apply, smul_apply, inner_add_right,
    ContinuousLinearMap.comp_apply, inner_smul_right x _ (q : ℂ),
    ContinuousLinearMap.adjoint_inner_right, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem weightOp_injective {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (L : H →L[ℂ] V) (q : ℝ) (hq : 0 ≤ q) : Function.Injective (weightOp L q) := by
  have h : ComplexCoercive (weightOp L q) 1 := by
    intro x
    rw [weighted_inner, one_mul]
    have h₁ : (inner ℂ x x).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    have h₂ : (inner ℂ (L x) (L x)).re = ‖L x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [h₁, h₂]
    exact le_add_of_nonneg_right (mul_nonneg hq (sq_nonneg _))
  exact (h.bijective zero_lt_one).1

/-- Compatibility of a graph multiplier with its L² action F and its three
first-derivative multipliers D. -/
structure GraphMultiplier (k : Phase) (F : CellL2 →L[ℂ] CellL2)
    (D : Fin 3 → CellL2 →L[ℂ] CellL2) (T : formGraph k →L[ℂ] formGraph k) : Prop where
  value : ∀ u, formGraphValue k (T u) = F (formGraphValue k u)
  grad : ∀ u j, formGraphGrad k j (T u) = F (formGraphGrad k j u) + D j (formGraphValue k u)

/-- Strict L² coercivity and the weak product rule imply invertibility on the
full graph for any bounded multiplier and bounded first derivatives. -/
theorem graphMultiplier_bijective {k : Phase} {F : CellL2 →L[ℂ] CellL2}
    {D : Fin 3 → CellL2 →L[ℂ] CellL2} {T : formGraph k →L[ℂ] formGraph k}
    (h : GraphMultiplier k F D T) {m : ℝ} (hm : 0 < m) (hF : ComplexCoercive (H := CellL2) F m) :
    Function.Bijective T := by
  let V := formGraphValue k
  let G := formGraphGrad k
  let q := (∑ i, ‖D i‖^2/m)/m
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hT : ComplexCoercive (H := formGraph k) ((weightOp V q).comp T) (m/2) := by
    intro u
    change _ ≤ (inner ℂ u (weightOp V q (T u))).re
    rw [weighted_inner, graph_inner_coords, Complex.add_re, Complex.re_sum]
    have hV : V (T u) = F (V u) := h.value u
    have hG (i) : G i (T u) = F (G i u) + D i (V u) := h.grad u i
    change _ ≤ (inner ℂ (V u) (V (T u))).re +
      (∑ i, (inner ℂ (G i u) (G i (T u))).re) + q*(inner ℂ (V u) (V (T u))).re
    simp only [hV, hG, inner_add_right, Complex.add_re]
    have hnorm : ‖u‖^2 = ‖V u‖^2 + ∑ i, ‖G i u‖^2 := formGraph_norm_sq k u
    rw [hnorm, mul_add, Finset.mul_sum]
    have hgrad (i : Fin 3) := (commutator_cost (D i) (G i u) (V u) m hm).trans
      (add_le_add (add_le_add (hF (G i u)) le_rfl) le_rfl)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hgrad i)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hs
    have hqeq : q*m = ∑ i, ‖D i‖^2 / m := by dsimp only [q]; field_simp
    have hadd := mul_le_mul_of_nonneg_left (hF (V u)) hq
    rw [← mul_assoc, hqeq] at hadd
    have hv := hF (V u)
    change m*‖V u‖^2 ≤ (inner ℂ (V u) (F (V u))).re at hv
    have hvhalf := mul_le_mul_of_nonneg_right (show m/2 ≤ m by linarith) (sq_nonneg ‖V u‖)
    linarith only [hs, hv, hvhalf, hadd]
  have hbij := hT.bijective (half_pos hm)
  exact ⟨fun _ _ h => hbij.1 (congrArg (weightOp V q) h), fun y => by
    obtain ⟨x, hx⟩ := hbij.2 (weightOp V q y)
    exact ⟨x, weightOp_injective V q hq hx⟩⟩

theorem fourierScalarGraphMultiplier (k : Phase) (S : Finset Index) (b : Index → ℂ) :
    GraphMultiplier k (fourierScalarL2Mul S b)
      (fun j => fourierScalarL2Mul S (fun r => b r * ((2*Real.pi*r j : ℝ) : ℂ)))
      (fourierScalarGraphMul k S b) :=
  ⟨fourierScalarGraphMul_value k S b, fourierScalarGraphMul_leibniz k S b⟩

/-- Multiplication by a finite complex Fourier polynomial whose real part is
bounded below by a positive constant is bijective on every real-phase graph. -/
theorem fourierScalarGraphMul_bijective (k : Phase) (S : Finset Index) (b : Index → ℂ) (m : ℝ)
    (hm : 0 < m) (hf : ∀ x : Cell, m ≤ (∑ r ∈ S, b r * mFourier r x).re) :
    Function.Bijective (fourierScalarGraphMul k S b) :=
  graphMultiplier_bijective (fourierScalarGraphMultiplier k S b) hm (fourierScalarL2Mul_coercive S b hf)

/-- The inverse multiplier is bounded in the form norm. -/
def fourierScalarGraphMulEquiv (k : Phase) (S : Finset Index) (b : Index → ℂ) (m : ℝ)
    (hm : 0 < m) (hf : ∀ x : Cell, m ≤ (∑ r ∈ S, b r * mFourier r x).re) :
    formGraph k ≃L[ℂ] formGraph k :=
  ContinuousLinearEquiv.ofBijective (fourierScalarGraphMul k S b)
    (LinearMap.ker_eq_bot.mpr (fourierScalarGraphMul_bijective k S b m hm hf).1)
    (LinearMap.range_eq_top.mpr (fourierScalarGraphMul_bijective k S b m hm hf).2)

@[simp] theorem fourierScalarGraphMulEquiv_apply (k : Phase) (S : Finset Index) (b : Index → ℂ)
    (m : ℝ) (hm : 0 < m) (hf : ∀ x : Cell, m ≤ (∑ r ∈ S, b r * mFourier r x).re)
    (u : formGraph k) :
    fourierScalarGraphMulEquiv k S b m hm hf u = fourierScalarGraphMul k S b u := rfl

/-- On physical values the bounded graph inverse is ordinary division by f. -/
theorem fourierScalarGraphMul_inverse_value_ae (k : Phase) (S : Finset Index) (b : Index → ℂ)
    (m : ℝ) (hm : 0 < m) (hf : ∀ x : Cell, m ≤ (∑ r ∈ S, b r * mFourier r x).re)
    (u : formGraph k) : ∀ᵐ x ∂(volume : Measure Cell),
    formGraphValue k ((fourierScalarGraphMulEquiv k S b m hm hf).symm u) x =
      formGraphValue k u x / (∑ r ∈ S, b r * mFourier r x) := by
  let B := fourierScalarGraphMulEquiv k S b m hm hf
  have h := fourierScalarGraphMul_value k S b (B.symm u)
  have heq : fourierScalarGraphMul k S b (B.symm u) = u := B.apply_symm_apply _
  rw [heq] at h
  have hprod := fourierScalarL2Mul_ae S b (formGraphValue k (B.symm u))
  rw [← h] at hprod
  filter_upwards [hprod] with x hx
  have hn : (∑ r ∈ S, b r * mFourier r x) ≠ 0 := by
    intro hz
    have hpos := hm.trans_le (hf x)
    simp only [hz, Complex.zero_re, lt_self_iff_false] at hpos
  exact (eq_div_iff hn).mpr ((mul_comm _ _).trans hx.symm)

end PeriodicAcoustic
