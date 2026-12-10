import PeriodicAcoustic.AxialPathGenericity
import PeriodicAcoustic.WeightedComplexExterior
import PeriodicAcoustic.AxialSlopeSign
import PeriodicAcoustic.MatrixElement
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! One positive resolvent implements the gap sign on the physical weak
graph. The adjustment that yields dense all-energy omission changes only
the selected constant diagonal coefficient of a finite-Fourier tensor. -/

noncomputable section

open MeasureTheory Set UnitAddTorus Polynomial
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

open private graphFourierCoeff graphFourierCoeff_apply graphFourierMultiplier
  graphFourierMultiplierLinear graphFourierMultiplierLinear_coeff from PeriodicAcoustic.WeightedComplexExterior

attribute [local instance] circleHaarMeasureSpace

/-- The continuous sign profile on the compactified positive resolvent
axis takes the value one at zero. Its polynomial approximation controls
the signs simultaneously throughout a slope gap. -/
theorem exists_resolvent_polynomial_sign (b μ₀ d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    ∃ p : ℝ[X], |p.eval 0 - 1| < 1/2 ∧
      ∀ r : ℝ, 0 ≤ r → d ≤ |r-μ₀| →
        |p.eval (r+b)⁻¹ - (if r < μ₀ then -1 else 1)| < 1/2 ∧
          ∀ μ : ℝ, |μ-μ₀| < d → |r-μ| / 2 ≤ (r-μ) * p.eval (r+b)⁻¹ := by
  let c := μ₀+b
  let ε := d / (|c|+d)
  have hden : 0 < |c|+d := add_pos_of_nonneg_of_pos (abs_nonneg c) hd
  have hε : 0 < ε := div_pos hd hden
  have hε₁ : ε ≤ 1 := (div_le_one hden).mpr (le_add_of_nonneg_left (abs_nonneg _))
  let f (x : ℝ) := max (-1) (min 1 ((1 - c*x)/ε))
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 b⁻¹ f hf.continuousOn (1/2) (by norm_num)
  have hf₀ : f 0 = 1 := by
    simp only [f, mul_zero, sub_zero]
    rw [min_eq_left ((le_div_iff₀ hε).mpr (by simpa using hε₁)), max_eq_right (by norm_num)]
  refine ⟨p, ?_, fun r hr hgap => ?_⟩
  · simpa only [hf₀] using hp 0 ⟨le_rfl, inv_nonneg.mpr hb.le⟩
  have hrb : 0 < r+b := add_pos_of_nonneg_of_pos hr hb
  let x := (r+b)⁻¹
  have hx : x ∈ Icc 0 b⁻¹ := ⟨inv_nonneg.mpr hrb.le,
    (inv_le_inv₀ hrb hb).2 (le_add_of_nonneg_left hr)⟩
  have happrox := hp x hx
  have hfrac : 1 - c*x = (r-μ₀)/(r+b) := by
    dsimp [c,x]
    field_simp [hrb.ne']
    ring
  have hh : r+b ≤ |r-μ₀| + |c| := by
    have h := add_le_add (le_abs_self (r-μ₀)) (le_abs_self c)
    dsimp [c] at h ⊢
    linarith only [h]
  have hδ : ε ≤ |r-μ₀| / (r+b) := by
    apply (le_div_iff₀ hrb).mpr
    change (d / (|c| + d)) * (r+b) ≤ |r-μ₀|
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    have h := mul_le_mul_of_nonneg_left hh hd.le
    have h' := mul_le_mul_of_nonneg_right hgap (abs_nonneg c)
    nlinarith only [h,h']
  by_cases hside : μ₀ ≤ r
  · have h₁ : r-μ₀ ≥ d := by simpa [abs_of_nonneg (sub_nonneg.mpr hside)] using hgap
    have hfx : f x = 1 := by
      change max (-1) (min 1 ((1-c*x)/ε)) = 1
      rw [hfrac]
      rw [min_eq_left ((le_div_iff₀ hε).mpr (by
        simpa [abs_of_nonneg (sub_nonneg.mpr hside)] using hδ)), max_eq_right (by norm_num)]
    rw [hfx] at happrox
    refine ⟨by simpa [x, not_lt.mpr hside] using happrox, fun μ hμ => ?_⟩
    have h₂ : 0 ≤ r-μ := by linarith only [h₁,(abs_lt.mp hμ).2]
    rw [abs_of_nonneg h₂, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith only [(abs_lt.mp happrox).1]) h₂
  · have hside' : r < μ₀ := lt_of_not_ge hside
    have h₁ : -(r-μ₀) ≥ d := by simpa [abs_of_neg (sub_neg.mpr hside')] using hgap
    have hfx : f x = -1 := by
      change max (-1) (min 1 ((1-c*x)/ε)) = -1
      rw [hfrac]
      apply max_eq_left
      apply (min_le_right _ _).trans
      apply (div_le_iff₀ hε).mpr
      have h := neg_le_neg hδ
      rw [abs_of_neg (sub_neg.mpr hside'), neg_div, neg_neg] at h
      simpa using h
    rw [hfx] at happrox
    refine ⟨by simpa [x, hside'] using happrox, fun μ hμ => ?_⟩
    have h₂ : r-μ ≤ 0 := by linarith only [h₁,(abs_lt.mp hμ).1]
    rw [abs_of_nonpos h₂, show -(r-μ)/2 = (r-μ)*(-1/2) by ring]
    exact mul_le_mul_of_nonpos_left (by linarith only [(abs_lt.mp happrox).2]) h₂

private theorem axialResolventMode_le (k : Phase) (j : Fin 3) (b : ℝ) (hb : 0 < b) (n : Index) :
    ‖(((momentum k n j ^ 2 + b)⁻¹ : ℝ) : ℂ)‖ ≤ b⁻¹ := by
  have hn := sq_nonneg (momentum k n j)
  have hp : 0 < momentum k n j ^ 2+b := add_pos_of_nonneg_of_pos hn hb
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (inv_le_inv₀ hp hb).2 (le_add_of_nonneg_left hn)

/-- The single axial resolvent, represented by its exact Fourier diagonal
on the shifted physical form graph. -/
def axialFormGraphResolvent (k : Phase) (j : Fin 3) (b : ℝ) (hb : 0 < b) :
    formGraph k →L[ℂ] formGraph k :=
  (formGraphShift 0 k).toContinuousLinearMap.comp
    ((graphFourierMultiplier (fun n => ((momentum k n j ^ 2+b)⁻¹ : ℝ)) b⁻¹
      (inv_nonneg.mpr hb.le) (axialResolventMode_le k j b hb)).comp
      (formGraphShift k 0).toContinuousLinearMap)

theorem axialFormGraphResolvent_value_coeff (k : Phase) (j : Fin 3) (b : ℝ) (hb : 0 < b)
    (u : formGraph k) (n : Index) :
    mFourierCoeff (formGraphValue k (axialFormGraphResolvent k j b hb u)) n =
      ((momentum k n j ^ 2+b)⁻¹ : ℝ) * mFourierCoeff (formGraphValue k u) n := by
  let q (m : Index) : ℂ := ((momentum k m j ^ 2+b)⁻¹ : ℝ)
  let Q := graphFourierMultiplier q b⁻¹ (inv_nonneg.mpr hb.le) (axialResolventMode_le k j b hb)
  change mFourierCoeff (formGraphValue k (formGraphShift 0 k (Q (formGraphShift k 0 u)))) n = _
  rw [formGraphValue_shift, ← graphFourierCoeff_apply]
  change graphFourierCoeff n (graphFourierMultiplierLinear q b⁻¹ (axialResolventMode_le k j b hb)
    (formGraphShift k 0 u)) = _
  rw [graphFourierMultiplierLinear_coeff, graphFourierCoeff_apply, formGraphValue_shift]

/-- The diagonal is the weak inverse of the axial square plus the
positive scalar shift. No second derivative is required of the input. -/
theorem axialFormGraphResolvent_weak_inverse (k : Phase) (j : Fin 3) (b : ℝ) (hb : 0 < b)
    (v u : formGraph k) :
    let w := axialFormGraphResolvent k j b hb u
    inner ℂ (formGraphGrad k j v) (formGraphGrad k j w) +
      (b : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k w) =
        inner ℂ (formGraphValue k v) (formGraphValue k u) := by
  let w := axialFormGraphResolvent k j b hb u
  have hs (f g : CellL2) : HasSum (fun n => conj (mFourierCoeff f n) * mFourierCoeff g n) (inner ℂ f g) := by
    simpa only [L2.inner_def, RCLike.inner_apply'] using hasSum_prod_mFourierCoeff f g
  have hleft := (hs (formGraphGrad k j v) (formGraphGrad k j w)).add
    ((hs (formGraphValue k v) (formGraphValue k w)).mul_left (b : ℂ))
  have hright := hs (formGraphValue k v) (formGraphValue k u)
  apply hleft.unique
  apply hright.congr_fun
  intro n
  have hg (x : formGraph k) : mFourierCoeff (formGraphGrad k j x) n =
      (momentum k n j : ℂ) * mFourierCoeff (formGraphValue k x) n :=
    (mem_formGraph k _).mp x.property j n
  have hw := axialFormGraphResolvent_value_coeff k j b hb u n
  change mFourierCoeff (formGraphValue k w) n = _ at hw
  rw [hg v, hg w, hw, map_mul, Complex.conj_ofReal]
  have ht : ((momentum k n j ^ 2+b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (add_pos_of_nonneg_of_pos (sq_nonneg (momentum k n j)) hb).ne'
  change _ = conj (mFourierCoeff (formGraphValue k v) n) * mFourierCoeff (formGraphValue k u) n
  push_cast at ht ⊢
  field_simp [ht]

/-- Apply a real polynomial to a bounded complex-linear operator. -/
def evalRealOperatorPolynomial {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (p : ℝ[X]) (R : H →L[ℂ] H) : H →L[ℂ] H :=
  p.eval₂ ((algebraMap ℂ (H →L[ℂ] H)).comp Complex.ofRealHom) R

private theorem evalRealOperatorPolynomial_coeff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : H →L[ℂ] ℂ) (R : H →L[ℂ] H) (x : ℝ)
    (hR : ∀ u, D (R u) = (x : ℂ)*D u) (p : ℝ[X]) (u : H) :
    D (evalRealOperatorPolynomial p R u) = ((p.eval x : ℝ) : ℂ)*D u := by
  have hpow (n : ℕ) (u : H) : D ((R^n) u) = (x : ℂ)^n * D u := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, hR, ih, pow_succ', mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [evalRealOperatorPolynomial, Polynomial.eval₂_add, add_apply, map_add]
    rw [← evalRealOperatorPolynomial, ← evalRealOperatorPolynomial, hp, hq, Polynomial.eval_add,
      Complex.ofReal_add, add_mul]
  | monomial n r =>
    rw [evalRealOperatorPolynomial, Polynomial.eval₂_monomial, Polynomial.eval_monomial,
      RingHom.comp_apply]
    change D (((algebraMap ℂ (H →L[ℂ] H) (r : ℂ))*R^n) u) = _
    rw [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, smul_apply,
      one_apply_eq_self, map_smul, hpow, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_pow, mul_assoc]

theorem axialFormGraphResolvent_polynomial_value_coeff (k : Phase) (j : Fin 3) (b : ℝ) (hb : 0 < b)
    (p : ℝ[X]) (u : formGraph k) (n : Index) :
    mFourierCoeff (formGraphValue k (evalRealOperatorPolynomial p (axialFormGraphResolvent k j b hb) u)) n =
      ((p.eval ((momentum k n j ^ 2+b)⁻¹) : ℝ) : ℂ) * mFourierCoeff (formGraphValue k u) n := by
  let D := (coefficientCLM n).comp (formGraphValue k)
  have hD (v : formGraph k) : D v = mFourierCoeff (formGraphValue k v) n := coefficientCLM_apply n _
  simp only [← hD]
  apply evalRealOperatorPolynomial_coeff
  intro v
  simp only [hD, axialFormGraphResolvent_value_coeff]

private theorem hasSum_realMultiplier_inner (q : Index → ℝ) (f g : CellL2)
    (hg : ∀ n, mFourierCoeff g n = (q n : ℂ)*mFourierCoeff f n) :
    HasSum (fun n => q n * ‖mFourierCoeff f n‖^2) (inner ℂ g f).re := by
  have h : HasSum (fun n => conj (mFourierCoeff g n) * mFourierCoeff f n) (inner ℂ g f) := by
    simpa only [L2.inner_def, RCLike.inner_apply'] using hasSum_prod_mFourierCoeff g f
  refine (Complex.hasSum_re h).congr_fun (fun n => ?_)
  rw [hg, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul,
    Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- Testing by a polynomial of one axial resolvent yields at least half
the spectral-gap floor at every nearby slope. -/
theorem axial_resolvent_polynomial_gap_sign_test (k : Phase) (j : Fin 3) (b μ₀ d : ℝ)
    (hb : 0 < b) (hd : 0 < d) (hgap₀ : ∀ n : Index, d ≤ |momentum k n j ^ 2-μ₀|) :
    ∃ p : ℝ[X], |p.eval 0-1| < 1/2 ∧ ∀ μ d' : ℝ, |μ-μ₀| < d →
      (∀ n : Index, d' ≤ |momentum k n j ^ 2-μ|) → ∀ u : formGraph k,
        let v := evalRealOperatorPolynomial p (axialFormGraphResolvent k j b hb) u
        (d'/2) * ‖formGraphValue k u‖^2 ≤
          (inner ℂ (formGraphGrad k j v) (formGraphGrad k j u)).re -
            μ * (inner ℂ (formGraphValue k v) (formGraphValue k u)).re := by
  obtain ⟨p, hp₀, hp⟩ := exists_resolvent_polynomial_sign b μ₀ d hb hd
  refine ⟨p, hp₀, fun μ d' hμ hgap u => ?_⟩
  let v := evalRealOperatorPolynomial p (axialFormGraphResolvent k j b hb) u
  let q (n : Index) := p.eval ((momentum k n j ^ 2+b)⁻¹)
  let f := formGraphValue k u
  let g := formGraphGrad k j u
  have hf (n : Index) : mFourierCoeff (formGraphValue k v) n = (q n : ℂ)*mFourierCoeff f n :=
    axialFormGraphResolvent_polynomial_value_coeff k j b hb p u n
  have hgrad (w : formGraph k) (n : Index) :
      mFourierCoeff (formGraphGrad k j w) n = (momentum k n j : ℂ)*mFourierCoeff (formGraphValue k w) n :=
    (mem_formGraph k _).mp w.property j n
  have hg (n : Index) : mFourierCoeff (formGraphGrad k j v) n = (q n : ℂ)*mFourierCoeff g n := by
    change _ = (q n : ℂ)*mFourierCoeff (formGraphGrad k j u) n
    rw [hgrad, hgrad, hf]
    ring
  have hs := (hasSum_realMultiplier_inner q g _ hg).sub ((hasSum_realMultiplier_inner q f _ hf).mul_left μ)
  have hmass : HasSum (fun n => (d'/2) * ‖mFourierCoeff f n‖ ^ 2) ((d'/2) * ‖f‖ ^ 2) := by
    rw [← mass_eq_norm]
    exact ((hasSum_sq_mFourierCoeff f).summable.hasSum).mul_left _
  apply hasSum_le _ hmass hs
  intro n
  have h := (hp (momentum k n j ^ 2) (sq_nonneg _) (hgap₀ n)).2 μ hμ
  have hn : d'/2 ≤ (momentum k n j ^ 2 - μ)*q n := by
    exact (div_le_div_of_nonneg_right (hgap n) (by norm_num)).trans h
  change _ ≤ q n * ‖mFourierCoeff (formGraphGrad k j u) n‖^2 - μ*(q n * ‖mFourierCoeff f n‖^2)
  rw [hgrad, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  calc
    _ ≤ ((momentum k n j ^ 2 - μ)*q n)*‖mFourierCoeff f n‖^2 :=
      mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    _ = _ := by ring

theorem axial_resolvent_polynomial_of_omitted_slope (k : Phase) (j : Fin 3) (b μ₀ : ℝ)
    (hb : 0 < b) (hmiss : μ₀ ∉ axialSquareValues (k j)) :
    ∃ d > 0, ∃ p : ℝ[X], |p.eval 0-1| < 1/2 ∧ ∀ μ d' : ℝ, |μ-μ₀| < d →
      (∀ n : Index, d' ≤ |momentum k n j ^ 2-μ|) → ∀ u : formGraph k,
        let v := evalRealOperatorPolynomial p (axialFormGraphResolvent k j b hb) u
        (d'/2) * ‖formGraphValue k u‖^2 ≤
          (inner ℂ (formGraphGrad k j v) (formGraphGrad k j u)).re -
            μ * (inner ℂ (formGraphValue k v) (formGraphValue k u)).re := by
  obtain ⟨d, hd, hgap⟩ := axialSquareValues_gap hmiss
  exact ⟨d, hd, axial_resolvent_polynomial_gap_sign_test k j b μ₀ d hb hd
    (fun n => hgap _ (axialSquareValues_mem k j n))⟩

/-- The single-resolvent test can be used directly in the normalized
rescaled weak eigen-equation with a uniform background constant. -/
theorem axial_resolvent_gap_le_rescaled_energy (k : Phase) (j : Fin 3) (b μ₀ : ℝ)
    (hb : 0 < b) (hmiss : μ₀ ∉ axialSquareValues (k j)) {c : ℝ} (hc : 0 < c)
    (H : formGraph k →L[ℂ] formGraph k) (hH : ComplexCoercive H c) :
    ∃ d > 0, ∃ C > 0, ∀ μ d' r : ℝ, |μ-μ₀| < d → 0 ≤ r →
      (∀ n : Index, d' ≤ |momentum k n j ^ 2-μ|) →
      ∀ u : formGraph k, ‖formGraphValue k u‖ = 1 →
        (∀ v : formGraph k, inner ℂ (formGraphGrad k j v) (formGraphGrad k j u) +
          (r : ℂ) * inner ℂ v (H u) = (μ : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k u)) →
        d'/2 ≤ r * C * (inner ℂ u (H u)).re := by
  obtain ⟨d, hd, p, _, htest⟩ := axial_resolvent_polynomial_of_omitted_slope k j b μ₀ hb hmiss
  let P := evalRealOperatorPolynomial p (axialFormGraphResolvent k j b hb)
  let C := max 1 (‖P‖ * ‖H‖ / c)
  refine ⟨d, hd, C, zero_lt_one.trans_le (le_max_left _ _), fun μ d' r hμ hr hgap u hu heq => ?_⟩
  have hg := htest μ d' hμ hgap u
  change (d'/2) * ‖formGraphValue k u‖^2 ≤
    (inner ℂ (formGraphGrad k j (P u)) (formGraphGrad k j u)).re -
      μ * (inner ℂ (formGraphValue k (P u)) (formGraphValue k u)).re at hg
  rw [hu, one_pow, mul_one] at hg
  have hweak := congrArg Complex.re (heq (P u))
  simp only [Complex.add_re, Complex.re_ofReal_mul] at hweak
  have hmix : -(inner ℂ (P u) (H u)).re ≤ ‖P‖ * ‖H‖ * ‖u‖^2 := calc
    _ ≤ ‖inner ℂ (P u) (H u)‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖P u‖ * ‖H u‖ := norm_inner_le_norm _ _
    _ ≤ (‖P‖ * ‖u‖) * (‖H‖ * ‖u‖) :=
      mul_le_mul (P.le_opNorm u) (H.le_opNorm u) (norm_nonneg (H u))
        (mul_nonneg (norm_nonneg P) (norm_nonneg u))
    _ = _ := by ring
  let Q := (inner ℂ u (H u)).re
  have hqu : ‖u‖^2 ≤ Q / c := (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hH u)
  have hQ : 0 ≤ Q := (mul_nonneg hc.le (sq_nonneg _)).trans (hH u)
  calc
    d'/2 ≤ r * -(inner ℂ (P u) (H u)).re := by linarith only [hg,hweak]
    _ ≤ r * (‖P‖ * ‖H‖ * (Q/c)) := mul_le_mul_of_nonneg_left
      (hmix.trans (mul_le_mul_of_nonneg_left hqu (mul_nonneg (norm_nonneg P) (norm_nonneg H)))) hr
    _ = r * ((‖P‖ * ‖H‖ / c) * Q) := by ring
    _ ≤ r * (C * Q) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ) hr
    _ = r * C * Q := by ring

/-- The literal finite-Fourier path preserves every nonconstant
coefficient and adds the specified amount to one diagonal entry. -/
def TrigTensor.adjustAxialBackground (A : TrigTensor) (j : Fin 3) (s : ℝ) : TrigTensor :=
  { A with
    background := fun i l => A.background i l + s * axialStiffnessField j 0 i l
    background_symm := fun i l => by rw [A.background_symm i l, axialStiffnessField_symmetric j 0 i l] }

theorem TrigTensor.adjustAxialBackground_field (A : TrigTensor) (j : Fin 3) (s : ℝ) :
    (A.adjustAxialBackground j s).field = affineField A.field (axialStiffnessField j) s := by
  funext x i l
  simp only [TrigTensor.adjustAxialBackground, TrigTensor.field, affineField]
  change _ + s * axialStiffnessField j 0 i l + _ = _ + _ + s * axialStiffnessField j 0 i l
  ring

theorem TrigTensor.adjustAxialBackground_coefficient_of_ne_zero (A : TrigTensor) (j : Fin 3) (s : ℝ)
    (n : Index) (hn : n ≠ 0) (i l : Fin 3) :
    (A.adjustAxialBackground j s).coefficient n i l = A.coefficient n i l := by
  simp [TrigTensor.adjustAxialBackground, TrigTensor.coefficient, hn]

/-- Every finite-Fourier tensor with one free constant diagonal entry has
arbitrarily close all-energy no-flat adjustments preserving its data. -/
theorem TrigTensor.exists_small_noFlat_axialBackground (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hA : RealElliptic A.field a) (j : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioo (0 : ℝ) ε, NoFlatOn (A.adjustAxialBackground j s).field univ ∧
      (A.adjustAxialBackground j s).frequencies = A.frequencies ∧
      ∀ (n : Index), n ≠ 0 → ∀ i l, (A.adjustAxialBackground j s).coefficient n i l = A.coefficient n i l := by
  obtain ⟨s, hs, hno⟩ := exists_small_positive_axial_adjustment A.field A.boundedField A.field_symmetric ha hA j hε
  exact ⟨s, hs, by simpa only [A.adjustAxialBackground_field] using hno, rfl,
    fun n hn i l => A.adjustAxialBackground_coefficient_of_ne_zero j s n hn i l⟩

end PeriodicAcoustic
