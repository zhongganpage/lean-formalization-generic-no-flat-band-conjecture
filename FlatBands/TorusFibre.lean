import FlatBands.FourierTorus
import FlatBands.Fibre
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The periodic Bloch fibre form
The Fourier derivatives and bounded multipliers
adapt the corresponding constructions in PeriodicEigen/TorusElliptic.lean
from the related workspace project.
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace NNReal BigOperators ENNReal MeasureTheory lp
open InnerProductSpace NNReal Filter Metric MeasureTheory Complex
open UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local notation "⟪" x ", " y "⟫" => inner ℂ x y

namespace FlatBands
namespace TorusFibre

open FourierTorus

variable {n : ℕ}

private lemma weight_nonneg (n : ℕ) (m : Fin n → ℤ) : 0 ≤ weight n m := by
  unfold weight
  positivity

private lemma scaleWeight_nonneg (n : ℕ) (m : Fin n → ℤ) : 0 ≤ scaleWeight n m :=
  Real.sqrt_nonneg _

/-! ### §1. The multiplication operator by a bounded function -/

/-- Pointwise multiplication by an a.e.-bounded function on the torus as a continuous linear map
  on `L²(Tⁿ)`: `(mul g f) x = g x * f x`. The norm bound is the essential sup bound `C`. -/
noncomputable def mulₗ (g : T n →ₘ[volume] ℂ) (C : ℝ≥0) (hg : ∀ᵐ x, ‖g x‖₊ ≤ C) :
    L2T n →ₗ[ℂ] L2T n where
  toFun := fun f => ⟨g * (f : T n →ₘ[volume] ℂ), by
    refine Lp.mem_Lp_of_ae_le_mul (μ := (volume : Measure (T n))) (p := 2) (c := (C : ℝ)) (g := f) ?_
    filter_upwards [hg, AEEqFun.coeFn_mul (f := g) (g := (f : T n →ₘ[volume] ℂ))] with x hx hmul
    have hb : ‖g x‖ ≤ (C : ℝ) := by exact_mod_cast hx
    calc
      ‖((g * (f : T n →ₘ[volume] ℂ)) : T n →ₘ[volume] ℂ) x‖ = ‖g x * f x‖ := by
        exact congrArg norm hmul
      _ = ‖g x‖ * ‖f x‖ := norm_mul _ _
      _ ≤ (C : ℝ) * ‖f x‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)⟩
  map_add' := by
    intro f h
    apply Subtype.ext
    change g * ((f : T n →ₘ[volume] ℂ) + (h : T n →ₘ[volume] ℂ)) =
      g * (f : T n →ₘ[volume] ℂ) + g * (h : T n →ₘ[volume] ℂ)
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_add (g * (f : T n →ₘ[volume] ℂ))
        (g * (h : T n →ₘ[volume] ℂ)),
      AEEqFun.coeFn_add (f : T n →ₘ[volume] ℂ) (h : T n →ₘ[volume] ℂ),
      AEEqFun.coeFn_mul g ((f : T n →ₘ[volume] ℂ) + (h : T n →ₘ[volume] ℂ)),
      AEEqFun.coeFn_mul g (f : T n →ₘ[volume] ℂ),
      AEEqFun.coeFn_mul g (h : T n →ₘ[volume] ℂ)] with x h1 h2 h3 hf hh
    simp only [h1, h3, Pi.mul_apply, Pi.add_apply, h2, hf, hh, mul_add]
  map_smul' := by
    intro c f
    apply Subtype.ext
    change g * (c • (f : T n →ₘ[volume] ℂ)) = c • (g * (f : T n →ₘ[volume] ℂ))
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_smul c (g * (f : T n →ₘ[volume] ℂ)),
      AEEqFun.coeFn_smul c (f : T n →ₘ[volume] ℂ),
      AEEqFun.coeFn_mul g (f : T n →ₘ[volume] ℂ),
      AEEqFun.coeFn_mul g (c • (f : T n →ₘ[volume] ℂ))] with x h1 h2 h3 h4
    simp only [h4, h1, Pi.mul_apply, Pi.smul_apply, h2, h3, smul_eq_mul]
    ring

/-- The norm bound of the multiplication operator: `‖mul g f‖ ≤ C * ‖f‖`. -/
private lemma mulₗ_norm_le (g : T n →ₘ[volume] ℂ) (C : ℝ≥0) (hg : ∀ᵐ x, ‖g x‖₊ ≤ C)
    (f : L2T n) : ‖mulₗ g C hg f‖ ≤ (C : ℝ) * ‖f‖ := by
  exact Lp.norm_le_mul_norm_of_ae_le_mul (μ := (volume : Measure (T n))) (p := 2) (c := (C : ℝ))
    (f := mulₗ g C hg f) (g := f) (by
      filter_upwards [hg, AEEqFun.coeFn_mul (f := g) (g := (f : T n →ₘ[volume] ℂ))] with x hx hmul
      have hb : ‖g x‖ ≤ (C : ℝ) := by exact_mod_cast hx
      calc
        ‖(mulₗ g C hg f) x‖ = ‖g x * f x‖ := by
          exact congrArg norm hmul
        _ = ‖g x‖ * ‖f x‖ := norm_mul _ _
        _ ≤ (C : ℝ) * ‖f x‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- Pointwise multiplication by an a.e.-bounded function as a continuous linear operator on
  `L²(Tⁿ)`. -/
noncomputable def mulCLM (g : T n →ₘ[volume] ℂ) (C : ℝ≥0) (hg : ∀ᵐ x, ‖g x‖₊ ≤ C) :
    L2T n →L[ℂ] L2T n :=
  (mulₗ g C hg).mkContinuous (C : ℝ) (mulₗ_norm_le g C hg)

/-- The norm bound of the multiplication operator: `‖mulCLM g‖ ≤ C`. -/
lemma mulCLM_norm_le (g : T n →ₘ[volume] ℂ) (C : ℝ≥0) (hg : ∀ᵐ x, ‖g x‖₊ ≤ C) :
    ‖mulCLM g C hg‖ ≤ (C : ℝ) := by
  refine LinearMap.mkContinuous_norm_le (mulₗ g C hg) ?_ (mulₗ_norm_le g C hg)
  exact_mod_cast C.2

/-- The pointwise evaluation of the multiplication operator: `(mulCLM g f) x = g x * f x` a.e. -/
lemma mulCLM_coeFn (g : T n →ₘ[volume] ℂ) (C : ℝ≥0) (hg : ∀ᵐ x, ‖g x‖₊ ≤ C) (f : L2T n) :
    (mulCLM g C hg f) =ᵐ[volume] (fun x : T n => g x * f x) := by
  filter_upwards [AEEqFun.coeFn_mul (f := g) (g := (f : T n →ₘ[volume] ℂ))] with x hx
  simpa [mulCLM, mulₗ] using hx

/-- Multiplication operators with a.e.-equal multipliers are equal. -/
lemma mulCLM_ext {g₁ g₂ : T n →ₘ[volume] ℂ} (C₁ C₂ : ℝ≥0)
    (hg₁ : ∀ᵐ x, ‖g₁ x‖₊ ≤ C₁) (hg₂ : ∀ᵐ x, ‖g₂ x‖₊ ≤ C₂)
    (h : g₁ =ᵐ[volume] g₂) : mulCLM g₁ C₁ hg₁ = mulCLM g₂ C₂ hg₂ := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [h, mulCLM_coeFn g₁ C₁ hg₁ f, mulCLM_coeFn g₂ C₂ hg₂ f] with x hx hx₁ hx₂
  calc
    (mulCLM g₁ C₁ hg₁ f) x = g₁ x * f x := hx₁
    _ = g₂ x * f x := by rw [hx]
    _ = (mulCLM g₂ C₂ hg₂ f) x := hx₂.symm

/-- For a real-valued multiplier, the multiplication operator is self-adjoint:
  `⟪M w, z⟫ = ⟪w, M z⟫`. -/
lemma mulCLM_inner (g : T n →ₘ[volume] ℂ) (C : ℝ≥0) (hg : ∀ᵐ x, ‖g x‖₊ ≤ C)
    (hgreal : ∀ᵐ x, conj (g x) = g x) (w z : L2T n) :
    ⟪mulCLM g C hg w, z⟫ = ⟪w, mulCLM g C hg z⟫ := by
  calc
    ⟪mulCLM g C hg w, z⟫ = ∫ x : T n, ⟪(mulCLM g C hg w) x, z x⟫ := by rw [L2.inner_def]
    _ = ∫ x : T n, conj (g x * w x) * z x := by
          refine integral_congr_ae ?_
          filter_upwards [mulCLM_coeFn g C hg w] with x hx
          calc
            ⟪(mulCLM g C hg w) x, z x⟫ = conj ((mulCLM g C hg w) x) * z x  := by simp [mul_comm]
            _ = conj (g x * w x) * z x := by rw [hx]
    _ = ∫ x : T n, conj (w x) * (g x * z x) := by
          refine integral_congr_ae ?_
          filter_upwards [hgreal] with x hx
          rw [map_mul, hx]
          ring
    _ = ∫ x : T n, ⟪w x, (mulCLM g C hg z) x⟫ := by
          refine integral_congr_ae ?_
          filter_upwards [mulCLM_coeFn g C hg z] with x hx
          symm
          calc
            ⟪w x, (mulCLM g C hg z) x⟫ = conj (w x) * (mulCLM g C hg z) x  := by simp [mul_comm]
            _ = conj (w x) * (g x * z x) := by rw [hx]
    _ = ⟪w, mulCLM g C hg z⟫ := by rw [L2.inner_def]

private lemma mode_norm_le_scaleWeight (m : Fin n → ℤ) (j : Fin n) :
    ‖(m j : ℂ)‖ ≤ scaleWeight n m := by
  calc
    ‖(m j : ℂ)‖ = ‖m j‖ := by simp [Complex.norm_intCast, Int.norm_eq_abs]
    _ ≤ ‖m‖ := norm_le_pi_norm m j
    _ = Real.sqrt (‖m‖ ^ 2) := (Real.sqrt_sq (norm_nonneg m)).symm
    _ ≤ scaleWeight n m := by
      unfold scaleWeight weight
      exact Real.sqrt_le_sqrt (by linarith)

private lemma mode_mul_le_scale (j : Fin n) (u : H1Torus n) (m : Fin n → ℤ) :
    ‖(m j : ℂ) * u.coeff m‖ ≤ ‖scale u m‖ := by
  rw [show scale u m = scaleWeight n m • u.coeff m from rfl,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (scaleWeight_nonneg n m), norm_mul]
  exact mul_le_mul_of_nonneg_right (mode_norm_le_scaleWeight m j) (norm_nonneg _)

private lemma mem_derivativeCoeff (j : Fin n) (u : H1Torus n) :
    Memℓp (fun m : Fin n → ℤ => (m j : ℂ) * u.coeff m) 2 := by
  have h : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  apply (memℓp_gen_iff h).2
  apply Summable.of_norm_bounded ((memℓp_gen_iff h).1 (lp.memℓp (scale u)))
  intro m
  simpa [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _)] using
    pow_le_pow_left₀ (norm_nonneg _) (mode_mul_le_scale j u m) 2

/-- Fourier coefficient map for the multiplier with symbol `m ↦ m j`. -/
def derivativeCoeffₗ (j : Fin n) : H1Torus n →ₗ[ℂ] Coeff n where
  toFun u := ⟨fun m => (m j : ℂ) * u.coeff m, mem_derivativeCoeff j u⟩
  map_add' u v := by
    apply Subtype.ext
    funext m
    change (m j : ℂ) * (u.coeff m + v.coeff m) =
      (m j : ℂ) * u.coeff m + (m j : ℂ) * v.coeff m
    exact mul_add _ _ _
  map_smul' a u := by
    apply Subtype.ext
    funext m
    change (m j : ℂ) * (a * u.coeff m) = a * ((m j : ℂ) * u.coeff m)
    ring

private lemma norm_derivativeCoeffₗ_le (j : Fin n) (u : H1Torus n) :
    ‖derivativeCoeffₗ j u‖ ≤ ‖u‖ := by
  calc
    ‖derivativeCoeffₗ j u‖ ≤ ‖scale u‖ :=
      lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (mode_mul_le_scale j u)
    _ = ‖u‖ := scaleEquiv.norm_map u

/-- The multiplier with symbol `m ↦ m j` as a bounded map into the Fourier coefficient space. -/
def derivativeCoeff (j : Fin n) : H1Torus n →L[ℂ] Coeff n :=
  (derivativeCoeffₗ j).mkContinuous 1 (by simpa using norm_derivativeCoeffₗ_le j)

/-- The covariant derivative `D_j + k_j`, with `D_j = -i ∂_j`. -/
def covariantDerivative (k : Fin n → ℝ) (j : Fin n) : H1Torus n →L[ℂ] L2T n :=
  ((2 * (Real.pi : ℂ)) •
    ((fourierRepr n).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (derivativeCoeff j))) +
    (k j : ℂ) • h1TorusToL2

@[simp]
lemma fourierRepr_covariantDerivative (k : Fin n → ℝ) (j : Fin n) (u : H1Torus n)
    (m : Fin n → ℤ) :
    fourierRepr n (covariantDerivative k j u) m =
      (2 * (Real.pi : ℂ) * (m j : ℂ) + (k j : ℂ)) * u.coeff m := by
  simp only [covariantDerivative, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, map_add, map_smul,
    LinearIsometryEquiv.apply_symm_apply, fourierRepr_h1TorusToL2, lp.coeFn_add,
    lp.coeFn_smul, Pi.add_apply, Pi.smul_apply]
  change (2 * (Real.pi : ℂ)) * ((m j : ℂ) * u.coeff m) + (k j : ℂ) * u.coeff m = _
  ring

private lemma mode_norm_sq_le_sum (m : Fin n → ℤ) :
    ‖m‖ ^ 2 ≤ ∑ j : Fin n, (m j : ℝ) ^ 2 := by
  let b : ℝ := ∑ j : Fin n, (m j : ℝ) ^ 2
  have hb : 0 ≤ b := Finset.sum_nonneg (fun j _ => sq_nonneg (m j : ℝ))
  have h : ‖m‖ ≤ Real.sqrt b := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg b)).2
    intro j
    have hj : (m j : ℝ) ^ 2 ≤ b :=
      Finset.single_le_sum (fun i _ => sq_nonneg (m i : ℝ)) (Finset.mem_univ j)
    have he : ‖m j‖ ^ 2 = (m j : ℝ) ^ 2 := by
      rw [Int.norm_eq_abs, sq_abs]
    nlinarith [he, Real.sq_sqrt hb, norm_nonneg (m j), Real.sqrt_nonneg b]
  exact (pow_le_pow_left₀ (norm_nonneg m) h 2).trans_eq (Real.sq_sqrt hb)

private lemma norm_sq_eq_coeff_tsum (c : Coeff n) :
    ‖c‖ ^ 2 = ∑' m, ‖c m‖ ^ 2 := by
  simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c

private lemma summable_sq_coeff (c : Coeff n) :
    Summable (fun m => ‖c m‖ ^ 2) := by
  simpa [Real.rpow_two] using (memℓp_gen_iff
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp c)

private lemma mode_norm_sq_le_covariant (k : Fin n → ℝ) (m : Fin n → ℤ) :
    weight n m ≤ (1 + 2 * ∑ j : Fin n, k j ^ 2) +
      2 * ∑ j : Fin n, (2 * Real.pi * (m j : ℝ) + k j) ^ 2 := by
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hj (j : Fin n) :
      (m j : ℝ) ^ 2 ≤ 2 * k j ^ 2 + 2 * (2 * Real.pi * (m j : ℝ) + k j) ^ 2 := by
    have hm : |(m j : ℝ)| ≤ 2 * Real.pi * |(m j : ℝ)| := by
      simpa using mul_le_mul_of_nonneg_right hpi (abs_nonneg (m j : ℝ))
    have hs := pow_le_pow_left₀ (abs_nonneg (m j : ℝ)) hm 2
    rw [mul_pow, sq_abs] at hs
    nlinarith [sq_nonneg (2 * Real.pi * (m j : ℝ) + 2 * k j)]
  have h := (mode_norm_sq_le_sum m).trans (Finset.sum_le_sum (fun j _ => hj j))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  unfold weight
  linarith

/-- The covariant derivatives and the physical mass control the Sobolev norm. -/
lemma norm_sq_le_covariant (k : Fin n → ℝ) (u : H1Torus n) :
    ‖u‖ ^ 2 ≤ (1 + 2 * ∑ j : Fin n, k j ^ 2) * ‖h1TorusToL2 u‖ ^ 2 +
      2 * ∑ j : Fin n, ‖covariantDerivative k j u‖ ^ 2 := by
  let b : ℝ := 1 + 2 * ∑ j : Fin n, k j ^ 2
  let c : Fin n → Coeff n := fun j => fourierRepr n (covariantDerivative k j u)
  have hmass : ‖h1TorusToL2 u‖ ^ 2 = ∑' m, ‖u.coeff m‖ ^ 2 := by
    rw [← (fourierRepr n).norm_map (h1TorusToL2 u), fourierRepr_h1TorusToL2]
    exact norm_sq_eq_coeff_tsum _
  have hgrad (j : Fin n) : ‖covariantDerivative k j u‖ ^ 2 = ∑' m, ‖c j m‖ ^ 2 := by
    rw [← (fourierRepr n).norm_map (covariantDerivative k j u)]
    exact norm_sq_eq_coeff_tsum _
  have hweight : ‖u‖ ^ 2 = ∑' m, weight n m * ‖u.coeff m‖ ^ 2 := by
    rw [← scaleEquiv.norm_map u, norm_sq_eq_coeff_tsum]
    apply tsum_congr
    intro m
    rw [scaleEquiv_apply, norm_smul, Real.norm_of_nonneg (scaleWeight_nonneg n m),
      mul_pow, scaleWeight, Real.sq_sqrt (weight_nonneg n m)]
  have hc (j : Fin n) (m : Fin n → ℤ) :
      ‖c j m‖ ^ 2 = (2 * Real.pi * (m j : ℝ) + k j) ^ 2 * ‖u.coeff m‖ ^ 2 := by
    change ‖fourierRepr n (covariantDerivative k j u) m‖ ^ 2 = _
    rw [fourierRepr_covariantDerivative, norm_mul, mul_pow]
    have hcast : 2 * (Real.pi : ℂ) * (m j : ℂ) + (k j : ℂ) =
        ((2 * Real.pi * (m j : ℝ) + k j : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum : Summable (fun m : Fin n → ℤ => ∑ j : Fin n, ‖c j m‖ ^ 2) :=
    summable_sum (s := Finset.univ) (fun j _ => summable_sq_coeff (c j))
  have hmain : (∑' m, weight n m * ‖u.coeff m‖ ^ 2) ≤
      ∑' m, (b * ‖u.coeff m‖ ^ 2 + 2 * ∑ j : Fin n, ‖c j m‖ ^ 2) := by
    apply u.mem.tsum_le_tsum _ (((summable_sq_coeff u.coeff).mul_left b).add (hsum.mul_left 2))
    intro m
    have h := mul_le_mul_of_nonneg_right (mode_norm_sq_le_covariant k m) (sq_nonneg ‖u.coeff m‖)
    simpa only [hc, ← Finset.sum_mul, ← add_mul, ← mul_assoc] using h
  rw [hweight, hmass]
  simp_rw [hgrad]
  refine hmain.trans_eq ?_
  rw [Summable.tsum_add ((summable_sq_coeff u.coeff).mul_left b) (hsum.mul_left 2),
    _root_.tsum_mul_left, _root_.tsum_mul_left,
    Summable.tsum_finsetSum (fun j _ => summable_sq_coeff (c j))]

/-- Pull back the inner product in the two slots along bounded linear maps. -/
def sesqFromInner {Q E : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (L K : Q →L[ℂ] E) :
    Q →L⋆[ℂ] Q →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v u => ⟪L v, K u⟫)
      (by intro v w u; simp only [map_add, inner_add_left])
      (by intro c v u; simp only [map_smul, inner_smul_left, smul_eq_mul])
      (by intro v u w; simp only [map_add, inner_add_right])
      (by intro c v u; simp only [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]))
    (‖L‖ * ‖K‖) (fun v u => by
      calc
        ‖⟪L v, K u⟫‖ ≤ ‖L v‖ * ‖K u‖ := norm_inner_le_norm _ _
        _ ≤ (‖L‖ * ‖v‖) * (‖K‖ * ‖u‖) :=
          mul_le_mul (L.le_opNorm v) (K.le_opNorm u) (norm_nonneg _) (by positivity)
        _ = (‖L‖ * ‖K‖) * ‖v‖ * ‖u‖ := by ring)

@[simp]
lemma sesqFromInner_apply {Q E : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (L K : Q →L[ℂ] E) (v u : Q) :
    sesqFromInner L K v u = ⟪L v, K u⟫ := rfl

/-- Bounded real symmetric leading coefficient and bounded real potential on the torus. -/
structure Coefficients (n : ℕ) where
  A : Fin n → Fin n → (T n →ₘ[volume] ℂ)
  V : T n →ₘ[volume] ℂ
  boundA : ℝ≥0
  boundV : ℝ≥0
  boundedA : ∀ i j, ∀ᵐ x, ‖A i j x‖₊ ≤ boundA
  boundedV : ∀ᵐ x, ‖V x‖₊ ≤ boundV
  realA : ∀ i j, ∀ᵐ x, conj (A i j x) = A i j x
  realV : ∀ᵐ x, conj (V x) = V x
  symmA : ∀ i j, A i j = A j i

abbrev Form (n : ℕ) := H1Torus n →L⋆[ℂ] H1Torus n →L[ℂ] ℂ

/-- Multiplication by the leading matrix entry. -/
def Coefficients.mulA (D : Coefficients n) (i j : Fin n) : L2T n →L[ℂ] L2T n :=
  mulCLM (D.A i j) D.boundA (D.boundedA i j)

/-- Multiplication by the potential. -/
def Coefficients.mulV (D : Coefficients n) : L2T n →L[ℂ] L2T n :=
  mulCLM D.V D.boundV D.boundedV

/-- Principal form built from entrywise bounded multiplication. -/
def principalForm (k : Fin n → ℝ) (L : Fin n → Fin n → (L2T n →L[ℂ] L2T n)) : Form n :=
  ∑ p : Fin n × Fin n,
    sesqFromInner (covariantDerivative k p.1) ((L p.1 p.2).comp (covariantDerivative k p.2))

@[simp]
lemma principalForm_apply (k : Fin n → ℝ) (L : Fin n → Fin n → (L2T n →L[ℂ] L2T n))
    (v u : H1Torus n) :
    principalForm k L v u =
      ∑ p : Fin n × Fin n, ⟪covariantDerivative k p.1 v, L p.1 p.2 (covariantDerivative k p.2 u)⟫ := by
  simp [principalForm]

/-- The potential term of the physical fibre form. -/
def potentialForm (D : Coefficients n) : Form n :=
  sesqFromInner h1TorusToL2 (D.mulV.comp h1TorusToL2)

/-- The weak form of the unshifted Bloch fibre. -/
def blochForm (D : Coefficients n) (k : Fin n → ℝ) : Form n :=
  principalForm k D.mulA + potentialForm D

/-- Inner product in the physical `L²` space, pulled back to `H¹`. -/
def massForm : Form n := sesqFromInner h1TorusToL2 h1TorusToL2

/-- Form contributed by adding a constant to the chosen diagonal entry. -/
def axialForm (k : Fin n → ℝ) (j : Fin n) : Form n :=
  sesqFromInner (covariantDerivative k j) (covariantDerivative k j)

lemma axialForm_nonneg (k : Fin n → ℝ) (j : Fin n) (u : H1Torus n) :
    0 ≤ (axialForm k j u u).re := by
  change 0 ≤ RCLike.re ⟪covariantDerivative k j u, covariantDerivative k j u⟫
  rw [inner_self_eq_norm_sq]
  positivity

private lemma star_inner_swap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v u : E) : star ⟪v, u⟫ = ⟪u, v⟫ :=
  inner_conj_symm (𝕜 := ℂ) u v

private lemma real_inner_complex (v w : ℂ) :
    (⟪v, w⟫).re = (star w * v).re := by
  have h : ⟪w, v⟫ = star w * v := by simp [mul_comm]
  rw [← h, ← star_inner_swap v w, Complex.star_def, Complex.conj_re]

private lemma real_pairing_coeff_summable (v w : Coeff n) :
    Summable (fun m => (⟪v m, w m⟫).re) :=
  RCLike.reCLM.summable (lp.summable_inner (𝕜 := ℂ) v w)

private lemma real_pairing_coeff_tsum (v w : Coeff n) :
    (⟪v, w⟫).re = ∑' m, (⟪v m, w m⟫).re := by
  rw [lp.inner_eq_tsum]
  exact RCLike.re_tsum ℂ (lp.summable_inner (𝕜 := ℂ) v w)

/-- The real weak pairing of the perturbed entry is diagonal in the Fourier representation. -/
theorem qAxial_re_sub_inner_eq_tsum (k : Fin n → ℝ) (j : Fin n) (E : ℝ)
    (v w : H1Torus n) :
    (axialForm k j v w).re - E * (⟪h1TorusToL2 v, h1TorusToL2 w⟫).re =
      ∑' m, ((2 * Real.pi * (m j : ℝ) + k j) ^ 2 - E) *
        (star (w.coeff m) * v.coeff m).re := by
  let v' := fourierRepr n (covariantDerivative k j v)
  let w' := fourierRepr n (covariantDerivative k j w)
  have ha : (axialForm k j v w).re = ∑' m, (⟪v' m, w' m⟫).re := by
    change (⟪covariantDerivative k j v, covariantDerivative k j w⟫).re = _
    rw [← (fourierRepr n).inner_map_map (covariantDerivative k j v) (covariantDerivative k j w)]
    exact real_pairing_coeff_tsum v' w'
  have hb : (⟪h1TorusToL2 v, h1TorusToL2 w⟫).re =
      ∑' m, (⟪v.coeff m, w.coeff m⟫).re := by
    rw [← (fourierRepr n).inner_map_map (h1TorusToL2 v) (h1TorusToL2 w)]
    simpa only [fourierRepr_h1TorusToL2] using
      real_pairing_coeff_tsum (fourierRepr n (h1TorusToL2 v)) (fourierRepr n (h1TorusToL2 w))
  rw [ha, hb, ← _root_.tsum_mul_left, ← Summable.tsum_sub (real_pairing_coeff_summable v' w')
    ((real_pairing_coeff_summable v.coeff w.coeff).mul_left E)]
  apply tsum_congr
  intro m
  dsimp only [v', w', Pi.sub_apply]
  rw [real_inner_complex, real_inner_complex, fourierRepr_covariantDerivative,
    fourierRepr_covariantDerivative]
  let c : ℝ := 2 * Real.pi * (m j : ℝ) + k j
  have hcast : 2 * (Real.pi : ℂ) * (m j : ℂ) + (k j : ℂ) = (c : ℂ) := by
    dsimp [c]
    push_cast
    ring
  have hprod : star ((c : ℂ) * w.coeff m) * ((c : ℂ) * v.coeff m) =
      ((c ^ 2 : ℝ) : ℂ) * (star (w.coeff m) * v.coeff m) := by
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  rw [hcast, hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change c ^ 2 * (star (w.coeff m) * v.coeff m).re -
    E * (star (w.coeff m) * v.coeff m).re = (c ^ 2 - E) * (star (w.coeff m) * v.coeff m).re
  ring

/-- Multiplication by the coefficients after the diagonal perturbation. -/
def shiftedMulA (D : Coefficients n) (j₀ : Fin n) (s : ℂ) (i j : Fin n) :
    L2T n →L[ℂ] L2T n :=
  D.mulA i j + if (i, j) = (j₀, j₀) then s • ContinuousLinearMap.id ℂ _ else 0

/-- The diagonal operator update acts by the pointwise perturbed coefficient. -/
lemma shiftedMulA_coeFn (D : Coefficients n) (j₀ : Fin n) (s : ℂ) (i j : Fin n) (f : L2T n) :
    shiftedMulA D j₀ s i j f =ᵐ[volume]
      (fun x : T n => (D.A i j x + if (i, j) = (j₀, j₀) then s else 0) * f x) := by
  by_cases hij : (i, j) = (j₀, j₀)
  · simp only [shiftedMulA, hij, if_true, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, Coefficients.mulA]
    filter_upwards [Lp.coeFn_add (mulCLM (D.A i j) D.boundA (D.boundedA i j) f) (s • f),
      Lp.coeFn_smul s f, mulCLM_coeFn (D.A i j) D.boundA (D.boundedA i j) f] with x hx hs hA
    simp only [Pi.add_apply, Pi.smul_apply, hx, hs, hA, smul_eq_mul, add_mul]
  · simpa only [shiftedMulA, hij, if_false, add_zero, Coefficients.mulA] using
      mulCLM_coeFn (D.A i j) D.boundA (D.boundedA i j) f

/-- The physical one-entry perturbation gives an affine family of forms. -/
lemma principalForm_shiftedMulA (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n) (s : ℂ) :
    principalForm k (shiftedMulA D j₀ s) = principalForm k D.mulA + s • axialForm k j₀ := by
  ext v u
  simp only [principalForm_apply, add_apply, smul_apply,
    axialForm, sesqFromInner_apply]
  simp only [shiftedMulA, add_apply, inner_add_right, Finset.sum_add_distrib]
  congr 1
  let f : Fin n × Fin n → ℂ :=
    fun p => s * ⟪covariantDerivative k p.1 v, covariantDerivative k p.2 u⟫
  rw [show (∑ p : Fin n × Fin n, ⟪covariantDerivative k p.1 v,
      (if p = (j₀, j₀) then s • ContinuousLinearMap.id ℂ (L2T n) else 0)
        (covariantDerivative k p.2 u)⟫) = ∑ p, if p = (j₀, j₀) then f p else 0 from by
        apply Finset.sum_congr rfl
        intro p _
        split_ifs with hp
        · simp [f, inner_smul_right]
        · simp]
  simp [f, smul_eq_mul]

lemma Coefficients.mulA_symm (D : Coefficients n) (i j : Fin n) : D.mulA i j = D.mulA j i := by
  apply mulCLM_ext
  rw [D.symmA i j]

/-- Hermitian symmetry of the physical Bloch form. -/
lemma blochForm_hermitian (D : Coefficients n) (k : Fin n → ℝ) (v u : H1Torus n) :
    star (blochForm D k u v) = blochForm D k v u := by
  simp only [blochForm, add_apply, principalForm_apply, potentialForm, sesqFromInner_apply,
    ContinuousLinearMap.comp_apply, star_add, star_sum, star_inner_swap]
  congr 1
  · calc
      (∑ p : Fin n × Fin n,
          ⟪D.mulA p.1 p.2 (covariantDerivative k p.2 v), covariantDerivative k p.1 u⟫)
        = ∑ p : Fin n × Fin n,
            ⟪covariantDerivative k p.2 v, D.mulA p.2 p.1 (covariantDerivative k p.1 u)⟫ := by
          apply Finset.sum_congr rfl
          intro p _
          rw [show ⟪D.mulA p.1 p.2 (covariantDerivative k p.2 v), covariantDerivative k p.1 u⟫ =
              ⟪covariantDerivative k p.2 v, D.mulA p.1 p.2 (covariantDerivative k p.1 u)⟫ from
            mulCLM_inner _ _ _ (D.realA p.1 p.2) _ _, D.mulA_symm p.1 p.2]
      _ = ∑ p : Fin n × Fin n,
          ⟪covariantDerivative k p.1 v, D.mulA p.1 p.2 (covariantDerivative k p.2 u)⟫ :=
        Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))
          (fun p => ⟪covariantDerivative k p.1 v, D.mulA p.1 p.2 (covariantDerivative k p.2 u)⟫)
  · exact mulCLM_inner _ _ _ D.realV _ _

/-- The shifted Bloch form for a one-entry perturbation and a real mass shift. -/
def shiftedBlochForm (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n) (M : ℝ) (z : ℂ) :
    Form n :=
  principalForm k (shiftedMulA D j₀ z) + potentialForm D + (M : ℂ) • massForm

lemma shiftedBlochForm_eq_affine (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (M : ℝ) (z : ℂ) :
    shiftedBlochForm D k j₀ M z =
      (blochForm D k + (M : ℂ) • massForm) + z • axialForm k j₀ := by
  rw [shiftedBlochForm, principalForm_shiftedMulA, blochForm]
  abel

lemma shiftedBlochForm_hermitian (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (M s : ℝ) (v u : H1Torus n) :
    star (shiftedBlochForm D k j₀ M (s : ℂ) u v) =
      shiftedBlochForm D k j₀ M (s : ℂ) v u := by
  simp [shiftedBlochForm_eq_affine, add_apply, smul_apply, massForm, axialForm,
    smul_eq_mul, blochForm_hermitian, inner_conj_symm]

/-- Pointwise ellipticity of the perturbed principal coefficient on complex vectors. -/
def Elliptic (D : Coefficients n) (j₀ : Fin n) (s a : ℝ) : Prop :=
  ∀ᵐ x : T n, ∀ ξ : Fin n → ℂ,
    a * (∑ j, ‖ξ j‖ ^ 2) ≤
      ∑ p : Fin n × Fin n,
        (⟪ξ p.1, (D.A p.1 p.2 x + if p = (j₀, j₀) then (s : ℂ) else 0) * ξ p.2⟫).re

/-- Pointwise ellipticity gives a lower bound on the integrated principal form. -/
lemma elliptic_le_principalForm (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (s a : ℝ) (he : Elliptic D j₀ s a) (u : H1Torus n) :
    a * (∑ j, ‖covariantDerivative k j u‖ ^ 2) ≤
      (principalForm k (shiftedMulA D j₀ s) u u).re := by
  let f (j : Fin n) := covariantDerivative k j u
  let g (p : Fin n × Fin n) := shiftedMulA D j₀ s p.1 p.2 (f p.2)
  let l (j : Fin n) (x : T n) := (⟪f j x, f j x⟫).re
  let r (p : Fin n × Fin n) (x : T n) := (⟪f p.1 x, g p x⟫).re
  have hl (j : Fin n) : Integrable (l j) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (f j) (f j)).re
  have hr (p : Fin n × Fin n) : Integrable (r p) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (f p.1) (g p)).re
  have hae : ∀ᵐ x : T n, ∀ p : Fin n × Fin n, g p x =
      (D.A p.1 p.2 x + if p = (j₀, j₀) then (s : ℂ) else 0) * f p.2 x :=
    Filter.eventually_all.2 (fun p => shiftedMulA_coeFn D j₀ s p.1 p.2 (f p.2))
  have hpoint : ∀ᵐ x : T n, a * (∑ j, l j x) ≤ ∑ p, r p x := by
    filter_upwards [he, hae] with x hx hg
    simpa only [l, r, hg, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using
      hx (fun j => f j x)
  have hLeft (j : Fin n) : ∫ x, l j x = ‖f j‖ ^ 2 := by
    change (∫ x, RCLike.re ⟪f j x, f j x⟫) = _
    rw [integral_re (L2.integrable_inner _ _), ← L2.inner_def, inner_self_eq_norm_sq]
  have hRight (p : Fin n × Fin n) : ∫ x, r p x = (⟪f p.1, g p⟫).re := by
    change (∫ x, RCLike.re ⟪f p.1 x, g p x⟫) = _
    rw [integral_re (L2.integrable_inner _ _), ← L2.inner_def, RCLike.re_eq_complex_re]
  calc
    a * (∑ j, ‖f j‖ ^ 2) = ∫ x, a * (∑ j, l j x) := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => hl j)]
      simp_rw [hLeft]
    _ ≤ ∫ x, ∑ p, r p x := integral_mono_ae
      ((integrable_finsetSum _ (fun j _ => hl j)).const_mul a)
      (integrable_finsetSum _ (fun p _ => hr p)) hpoint
    _ = _ := by
      rw [integral_finsetSum _ (fun p _ => hr p), principalForm_apply, Complex.re_sum]
      simp_rw [hRight]
      rfl

/-- The potential term is bounded below by its negative essential-supremum bound. -/
lemma neg_boundV_le_potentialForm (D : Coefficients n) (u : H1Torus n) :
    -(D.boundV : ℝ) * ‖h1TorusToL2 u‖ ^ 2 ≤ (potentialForm D u u).re := by
  let f := h1TorusToL2 u
  have hm : ‖D.mulV‖ ≤ (D.boundV : ℝ) := mulCLM_norm_le _ _ _
  have h : ‖⟪f, D.mulV f⟫‖ ≤ (D.boundV : ℝ) * ‖f‖ ^ 2 := by
    calc
      ‖⟪f, D.mulV f⟫‖ ≤ ‖f‖ * ‖D.mulV f‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖ * (‖D.mulV‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (D.mulV.le_opNorm f) (norm_nonneg _)
      _ ≤ ‖f‖ * ((D.boundV : ℝ) * ‖f‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have hAbs := Complex.abs_re_le_norm ⟪f, D.mulV f⟫
  have hNeg := (neg_le_abs ⟪f, D.mulV f⟫.re).trans (hAbs.trans h)
  change -(D.boundV : ℝ) * ‖f‖ ^ 2 ≤ (⟪f, D.mulV f⟫).re
  linarith

/-- A concrete mass shift makes the elliptic Bloch form coercive on periodic `H¹`. -/
lemma shiftedBlochForm_coercive (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (M s a : ℝ) (ha : 0 < a) (he : Elliptic D j₀ s a)
    (hM : (D.boundV : ℝ) + (a / 2) * (1 + 2 * ∑ j : Fin n, k j ^ 2) ≤ M)
    (u : H1Torus n) :
    (a / 2) * ‖u‖ ^ 2 ≤ (shiftedBlochForm D k j₀ M s u u).re := by
  let b : ℝ := 1 + 2 * ∑ j : Fin n, k j ^ 2
  let x : ℝ := ‖h1TorusToL2 u‖ ^ 2
  let y : ℝ := ∑ j : Fin n, ‖covariantDerivative k j u‖ ^ 2
  have hS := mul_le_mul_of_nonneg_left (norm_sq_le_covariant k u) (show 0 ≤ a / 2 by positivity)
  have hA := elliptic_le_principalForm D k j₀ s a he u
  have hV := neg_boundV_le_potentialForm D u
  have hM' := mul_le_mul_of_nonneg_right hM (sq_nonneg ‖h1TorusToL2 u‖)
  have hMass : (((M : ℂ) • massForm (n := n)) u u).re = M * x := by
    change ((M : ℂ) * ⟪h1TorusToL2 u, h1TorusToL2 u⟫).re = M * x
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [shiftedBlochForm, add_apply, Complex.add_re, hMass]
  change (a / 2) * ‖u‖ ^ 2 ≤ _ + _ + M * x
  change (a / 2) * ‖u‖ ^ 2 ≤ (a / 2) * (b * x + 2 * y) at hS
  change a * y ≤ _ at hA
  change -(D.boundV : ℝ) * x ≤ _ at hV
  change ((D.boundV : ℝ) + (a / 2) * b) * x ≤ M * x at hM'
  linarith only [hS, hA, hV, hM']

/-- Compact-resolvent construction for a coercive shifted physical fibre. -/
def fibreFormEquiv (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n) (M s a : ℝ)
    (ha : 0 < a)
    (hcoer : ∀ u, a * ‖u‖ ^ 2 ≤ (shiftedBlochForm D k j₀ M (s : ℂ) u u).re) :
    H1Torus n ≃L[ℂ] H1Torus n :=
  Fibre.coerciveFormEquiv _ (shiftedBlochForm_hermitian D k j₀ M s) ha hcoer

/-- The compact resolvent on physical `L²` obtained from the weak form inverse. -/
def fibreResolvent (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n) (M : ℝ) (z : ℂ) :
    L2T n →L[ℂ] L2T n :=
  h1TorusToL2.comp
    ((Ring.inverse (Fibre.formOperator (shiftedBlochForm D k j₀ M z))).comp h1TorusToL2.adjoint)

lemma analyticAt_fibreResolvent (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (M s a : ℝ) (ha : 0 < a)
    (hcoer : ∀ u, a * ‖u‖ ^ 2 ≤ (shiftedBlochForm D k j₀ M (s : ℂ) u u).re) :
    AnalyticAt ℂ (fibreResolvent D k j₀ M) (s : ℂ) := by
  change AnalyticAt ℂ (fun z : ℂ => h1TorusToL2.comp
    ((Ring.inverse (Fibre.formOperator (shiftedBlochForm D k j₀ M z))).comp h1TorusToL2.adjoint))
      (s : ℂ)
  simp_rw [shiftedBlochForm_eq_affine]
  apply Fibre.analyticAt_affineFormResolvent
  rw [← shiftedBlochForm_eq_affine]
  exact Fibre.isUnit_formOperator_of_coercive _ (shiftedBlochForm_hermitian D k j₀ M s) ha hcoer

lemma fibreResolvent_eq_weakResolvent (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (M s a : ℝ) (ha : 0 < a)
    (hcoer : ∀ u, a * ‖u‖ ^ 2 ≤ (shiftedBlochForm D k j₀ M (s : ℂ) u u).re) :
    fibreResolvent D k j₀ M (s : ℂ) =
      Fibre.weakResolvent h1TorusToL2 (fibreFormEquiv D k j₀ M s a ha hcoer) := by
  rw [Fibre.weakResolvent_eq_ringInverse]
  simp [fibreFormEquiv, fibreResolvent]

lemma isCompactOperator_fibreResolvent (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (M : ℝ) (z : ℂ) : IsCompactOperator (fibreResolvent D k j₀ M z) :=
  (isCompactOperator_h1TorusToL2 (n := n)).comp_clm _

lemma isSelfAdjoint_fibreResolvent (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (M s a : ℝ) (ha : 0 < a)
    (hcoer : ∀ u, a * ‖u‖ ^ 2 ≤ (shiftedBlochForm D k j₀ M (s : ℂ) u u).re) :
    IsSelfAdjoint (fibreResolvent D k j₀ M (s : ℂ)) := by
  rw [fibreResolvent_eq_weakResolvent D k j₀ M s a ha hcoer]
  apply Fibre.weakResolvent_isSelfAdjoint
  rw [fibreFormEquiv, Fibre.coerciveFormEquiv_toContinuousLinearMap]
  exact Fibre.formOperator_isSelfAdjoint _ (shiftedBlochForm_hermitian D k j₀ M s)

end TorusFibre
end FlatBands
