import PeriodicAcoustic.R053DirectionalSobolev
import PeriodicAcoustic.R053DirectionalTranslationDerivative

/-! Distributional regularity for the shifted directional equation. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators Topology

namespace PeriodicAcoustic.Remark053

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev torusMeasure (d : Type*) [Fintype d] : Measure (UnitAddTorus d) := volume

/-- An essentially bounded measurable coefficient on the Haar torus. -/
structure BoundedTorusMultiplier (d : Type*) [Fintype d] where
  value : UnitAddTorus d → ℂ
  aestronglyMeasurable : AEStronglyMeasurable value (torusMeasure d)
  bound : ℝ
  norm_le : ∀ᵐ x ∂torusMeasure d, ‖value x‖ ≤ bound

namespace BoundedTorusMultiplier

variable {d : Type*} [Fintype d]

def ofReal (b : UnitAddTorus d → ℝ) (hb : AEStronglyMeasurable b (torusMeasure d))
    (K : ℝ) (hbK : ∀ᵐ x ∂torusMeasure d, |b x| ≤ K) : BoundedTorusMultiplier d where
  value x := (b x : ℂ)
  aestronglyMeasurable := Complex.continuous_ofReal.comp_aestronglyMeasurable hb
  bound := K
  norm_le := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hbK

private theorem memLp_top (b : BoundedTorusMultiplier d) :
    MemLp b.value ⊤ (torusMeasure d) :=
  memLp_top_of_bound b.aestronglyMeasurable b.bound b.norm_le

theorem memLp_l2 (b : BoundedTorusMultiplier d) : MemLp b.value 2 (torusMeasure d) :=
  MemLp.of_bound b.aestronglyMeasurable b.bound b.norm_le

def l2 (b : BoundedTorusMultiplier d) : TorusL2 d := b.memLp_l2.toLp b.value

theorem l2_ae (b : BoundedTorusMultiplier d) :
    ∀ᵐ x ∂torusMeasure d, b.l2 x = b.value x := b.memLp_l2.coeFn_toLp

private theorem product_memLp (b : BoundedTorusMultiplier d) (f : TorusL2 d) :
    MemLp (fun x => b.value x * f x) 2 (torusMeasure d) :=
  (Lp.memLp f).mul' b.memLp_top

def prodL2 (b : BoundedTorusMultiplier d) (f : TorusL2 d) : TorusL2 d :=
  (b.product_memLp f).toLp _

theorem prodL2_ae (b : BoundedTorusMultiplier d) (f : TorusL2 d) :
    ∀ᵐ x ∂torusMeasure d, b.prodL2 f x = b.value x * f x :=
  (b.product_memLp f).coeFn_toLp

private def prodLinear (b : BoundedTorusMultiplier d) : TorusL2 d →ₗ[ℂ] TorusL2 d where
  toFun := b.prodL2
  map_add' f g := by
    apply Lp.ext
    filter_upwards [b.prodL2_ae (f+g), b.prodL2_ae f, b.prodL2_ae g, Lp.coeFn_add f g,
      Lp.coeFn_add (b.prodL2 f) (b.prodL2 g)] with x hx hf hg hfg hsum
    simpa only [Pi.add_apply,hx,hf,hg,hfg,mul_add] using hsum.symm
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [b.prodL2_ae (z • f), b.prodL2_ae f,
      Lp.coeFn_smul z f, Lp.coeFn_smul z (b.prodL2 f)] with x hx hf hzf hmul
    change b.prodL2 (z • f) x = (z • b.prodL2 f : TorusL2 d) x
    rw [hx,hmul,hzf,Pi.smul_apply,Pi.smul_apply,hf,smul_eq_mul,smul_eq_mul]
    ring

def mulCLM (b : BoundedTorusMultiplier d) : TorusL2 d →L[ℂ] TorusL2 d :=
  b.prodLinear.mkContinuous b.bound (fun f => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [b.prodL2_ae f,b.norm_le] with x hx hb
    change ‖b.prodL2 f x‖ ≤ _
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _))

@[simp] theorem mulCLM_apply (b : BoundedTorusMultiplier d) (f : TorusL2 d) :
    b.mulCLM f = b.prodL2 f := rfl

end BoundedTorusMultiplier

variable {d : Type*} [Fintype d]

/-- The maximal weak directional derivative, tested by all Fourier characters. -/
def InDirectionalGraph (ω : d → ℝ) (u du : TorusL2 d) : Prop :=
  ∀ n : d → ℤ, mFourierCoeff du n =
    ((directionFrequency ω n : ℂ) * Complex.I) * mFourierCoeff u n

def shiftConstant (p τ : ℝ) : ℂ := (p : ℂ) * Complex.I - (τ : ℂ)

def covariantDirectionSymbol (ω : d → ℝ) (p τ : ℝ) (n : d → ℤ) : ℂ :=
  (directionFrequency ω n : ℂ) * Complex.I + shiftConstant p τ

theorem covariantDirectionSymbol_eq (ω : d → ℝ) (p τ : ℝ) (n : d → ℤ) :
    covariantDirectionSymbol ω p τ n = Complex.I * shiftedSymbol ω p τ n := by
  simp only [covariantDirectionSymbol,shiftedSymbol,shiftConstant,Complex.ofReal_add]
  linear_combination -(τ : ℂ) * Complex.I_mul_I

theorem covariantDirectionSymbol_ne_zero (ω : d → ℝ) (p τ : ℝ) (hτ : τ ≠ 0) (n : d → ℤ) :
    covariantDirectionSymbol ω p τ n ≠ 0 := by
  rw [covariantDirectionSymbol_eq]
  apply mul_ne_zero Complex.I_ne_zero
  apply norm_pos_iff.mp
  exact (abs_pos.mpr hτ).trans_le (shiftedSymbol_norm_ge ω p τ n)

theorem torusFourier_ext (f g : TorusL2 d)
    (h : ∀ n : d → ℤ, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  ext n
  simpa only [mFourierBasis_repr] using h n

theorem torusFourier_add (u v : TorusL2 d) (n : d → ℤ) :
    mFourierCoeff (u+v : TorusL2 d) n = mFourierCoeff u n + mFourierCoeff v n := by
  rw [← mFourierBasis_repr,← mFourierBasis_repr,← mFourierBasis_repr,map_add]
  rfl

theorem torusFourier_sub (u v : TorusL2 d) (n : d → ℤ) :
    mFourierCoeff (u-v : TorusL2 d) n = mFourierCoeff u n - mFourierCoeff v n := by
  rw [← mFourierBasis_repr,← mFourierBasis_repr,← mFourierBasis_repr,map_sub]
  rfl

theorem torusFourier_smul (c : ℂ) (u : TorusL2 d) (n : d → ℤ) :
    mFourierCoeff (c • u : TorusL2 d) n = c * mFourierCoeff u n := by
  rw [← mFourierBasis_repr,← mFourierBasis_repr,map_smul]
  rfl

theorem covariantGraph_iff (ω : d → ℝ) (p τ : ℝ) (u f : TorusL2 d) :
    (∀ n, covariantDirectionSymbol ω p τ n * mFourierCoeff u n = mFourierCoeff f n) ↔
    InDirectionalGraph ω u (f - shiftConstant p τ • u) := by
  constructor <;> intro h n
  · rw [torusFourier_sub,torusFourier_smul,← h n,covariantDirectionSymbol]
    ring
  · have hh := h n
    rw [torusFourier_sub,torusFourier_smul] at hh
    unfold covariantDirectionSymbol
    linear_combination -hh

theorem exists_covariant_preimage (ω : d → ℝ) (p τ : ℝ) (hτ : τ ≠ 0) (g : TorusL2 d) :
    ∃ w : TorusL2 d, ∀ n, covariantDirectionSymbol ω p τ n * mFourierCoeff w n = mFourierCoeff g n := by
  obtain ⟨w,hw,_⟩ := existsUnique_shifted_directional_preimage ω p τ hτ ((-Complex.I) • g)
  refine ⟨w, fun n => ?_⟩
  rw [covariantDirectionSymbol_eq,mul_assoc,hw n,torusFourier_smul,← mul_assoc]
  simp

/-- The distributional equation, paired with every Fourier character after
using B times the covariant derivative of u equals the covariant derivative
of B times u minus the weak derivative of B times u. -/
def DistributionalDirectionalEquation (ω : d → ℝ) (p τ : ℝ)
    (B DB V : BoundedTorusMultiplier d) (u : TorusL2 d) : Prop :=
  ∀ n : d → ℤ, covariantDirectionSymbol ω p τ n *
    (covariantDirectionSymbol ω p τ n * mFourierCoeff (B.prodL2 u) n -
      mFourierCoeff (DB.prodL2 u) n) = mFourierCoeff (V.prodL2 u) n

/-- Both the physical flux and the product B times u gain one derivative.
This is the first stage, which uses no division by B. -/
theorem regularize_directional_distribution (ω : d → ℝ) (p τ : ℝ) (hτ : τ ≠ 0)
    (B DB V : BoundedTorusMultiplier d) (u : TorusL2 d)
    (hu : DistributionalDirectionalEquation ω p τ B DB V u) :
    ∃ w : TorusL2 d,
      InDirectionalGraph ω w (V.prodL2 u - shiftConstant p τ • w) ∧
      InDirectionalGraph ω (B.prodL2 u)
        (w + DB.prodL2 u - shiftConstant p τ • B.prodL2 u) := by
  obtain ⟨w,hw⟩ := exists_covariant_preimage ω p τ hτ (V.prodL2 u)
  refine ⟨w,(covariantGraph_iff ω p τ w _).mp hw,
    (covariantGraph_iff ω p τ (B.prodL2 u) _).mp ?_⟩
  intro n
  have hh := mul_left_cancel₀ (covariantDirectionSymbol_ne_zero ω p τ hτ n)
    ((hu n).trans (hw n).symm)
  rw [torusFourier_add]
  linear_combination hh


end PeriodicAcoustic.Remark053
