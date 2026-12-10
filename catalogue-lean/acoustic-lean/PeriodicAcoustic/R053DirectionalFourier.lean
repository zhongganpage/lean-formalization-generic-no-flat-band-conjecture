import PeriodicAcoustic.Class42WoundTranslation
import PeriodicAcoustic.FourierDomain
import Mathlib.Tactic

/-! Fourier characters and the shifted directional graph on an arbitrary finite torus. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Remark053

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

abbrev TorusL2 (d : Type*) [Fintype d] :=
  Lp ℂ 2 (volume : Measure (UnitAddTorus d))

def flowPoint {d : Type*} (ω : d → ℝ) (s : ℝ) : UnitAddTorus d :=
  fun j => ((s * ω j : ℝ) : UnitAddCircle)

def directionFrequency {d : Type*} [Fintype d] (ω : d → ℝ) (n : d → ℤ) : ℝ :=
  2 * Real.pi * ∑ j, (n j : ℝ) * ω j

theorem mFourier_flowPoint {d : Type*} [Fintype d] (ω : d → ℝ) (n : d → ℤ) (s : ℝ) :
    mFourier n (flowPoint ω s) = Complex.exp ((directionFrequency ω n : ℂ) * Complex.I * s) := by
  simp only [mFourier, flowPoint, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  unfold directionFrequency
  push_cast
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Physical translation on the unit Haar torus at any finite rank. -/
def translate {d : Type*} [Fintype d] (y : UnitAddTorus d) : TorusL2 d →ₗᵢ[ℂ] TorusL2 d :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x+y) (measurePreserving_add_right volume y)

theorem translate_ae {d : Type*} [Fintype d] (y : UnitAddTorus d) (f : TorusL2 d) :
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus d)), translate y f x = f (x+y) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume y)

private theorem mFourier_add_point {d : Type*} [Fintype d] (n : d → ℤ) (x y : UnitAddTorus d) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem translate_coeff {d : Type*} [Fintype d] (y : UnitAddTorus d) (f : TorusL2 d) (n : d → ℤ) :
    mFourierCoeff (translate y f) n = mFourier (-n) (-y) * mFourierCoeff f n := by
  unfold mFourierCoeff
  rw [← integral_const_mul]
  simp only [smul_eq_mul]
  rw [← integral_add_right_eq_self
    (fun x : UnitAddTorus d => mFourier (-n) (-y) * (mFourier (-n) x * f x)) y]
  apply integral_congr_ae
  filter_upwards [translate_ae y f] with x hx
  rw [hx]
  have he : mFourier (-n) x = mFourier (-n) (x+y) * mFourier (-n) (-y) := by
    rw [← mFourier_add_point,add_neg_cancel_right]
  rw [he]
  ring

private theorem fourier_coeffLinear {d : Type*} [Fintype d] (f : TorusL2 d) (z : ℂ) (n : d → ℤ) :
    mFourierCoeff (z • f : TorusL2 d) n = z * mFourierCoeff f n := by
  rw [← mFourierBasis_repr,← mFourierBasis_repr,map_smul]
  rfl

private theorem expFrequency_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((a : ℂ)*Complex.I*s))
      ((a : ℂ)*Complex.I*Complex.exp ((a : ℂ)*Complex.I*t)) t := by
  have hbase : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa only [id_eq,Complex.ofReal_one] using (hasDerivAt_id t).ofReal_comp
  simpa only [mul_one,mul_comm] using
    (hbase.const_mul ((a : ℂ)*Complex.I)).cexp

/-- A nonzero torus state transforming by a single flow character has that
character at an actual dual-lattice frequency, with no closure operation. -/
theorem resonance_of_flow_character {d : Type*} [Fintype d]
    (ω : d → ℝ) (a : ℝ) (f : TorusL2 d) (hf : f ≠ 0)
    (h : ∀ s : ℝ, translate (flowPoint ω s) f =
      Complex.exp ((a : ℂ)*Complex.I*s) • f) :
    ∃ n : d → ℤ, directionFrequency ω n = a := by
  have hn : ∃ n : d → ℤ, mFourierCoeff f n ≠ 0 := by
    by_contra! hz
    apply hf
    apply mFourierBasis.repr.injective
    ext n
    simpa only [mFourierBasis_repr,map_zero,lp.coeFn_zero,Pi.zero_apply] using hz n
  obtain ⟨n,hn⟩ := hn
  have he (s : ℝ) : Complex.exp ((directionFrequency ω n : ℂ)*Complex.I*s) =
      Complex.exp ((a : ℂ)*Complex.I*s) := by
    have hs := congrArg (fun u : TorusL2 d => mFourierCoeff u n) (h s)
    have hy : -flowPoint ω s = flowPoint ω (-s) := by
      funext j
      simp [flowPoint]
    have hn' : directionFrequency ω (-n) = -directionFrequency ω n := by
      simp [directionFrequency,Finset.sum_neg_distrib]
    rw [translate_coeff,hy,mFourier_flowPoint,hn',fourier_coeffLinear] at hs
    simp only [Complex.ofReal_neg,neg_mul,mul_neg,neg_neg] at hs
    exact mul_right_cancel₀ hn hs
  have hl := expFrequency_hasDerivAt (directionFrequency ω n) 0
  have hr := expFrequency_hasDerivAt a 0
  rw [funext he] at hl
  have hd := hl.unique hr
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] at hd
  exact ⟨n,Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hd)⟩

def shiftedSymbol {d : Type*} [Fintype d] (ω : d → ℝ) (p τ : ℝ) (n : d → ℤ) : ℂ :=
  ((directionFrequency ω n + p : ℝ) : ℂ) + (τ : ℂ)*Complex.I

theorem shiftedSymbol_norm_ge {d : Type*} [Fintype d] (ω : d → ℝ)
    (p τ : ℝ) (n : d → ℤ) : |τ| ≤ ‖shiftedSymbol ω p τ n‖ := by
  simpa [shiftedSymbol,Complex.mul_im] using Complex.abs_im_le_norm (shiftedSymbol ω p τ n)

private theorem shiftedSymbol_ne_zero {d : Type*} [Fintype d] (ω : d → ℝ)
    (p τ : ℝ) (hτ : τ ≠ 0) (n : d → ℤ) : shiftedSymbol ω p τ n ≠ 0 :=
  norm_pos_iff.mp ((abs_pos.mpr hτ).trans_le (shiftedSymbol_norm_ge ω p τ n))

/-- For every L² load the nonreal shifted directional momentum has one
preimage in its maximal Fourier graph, including for dense frequencies. -/
theorem existsUnique_shifted_directional_preimage {d : Type*} [Fintype d]
    (ω : d → ℝ) (p τ : ℝ) (hτ : τ ≠ 0) (f : TorusL2 d) :
    ∃! u : TorusL2 d, ∀ n : d → ℤ,
      shiftedSymbol ω p τ n * mFourierCoeff u n = mFourierCoeff f n := by
  let c (n : d → ℤ) := mFourierCoeff f n / shiftedSymbol ω p τ n
  have hSummable : Summable fun n => ‖c n‖^2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
      (((hasSum_sq_mFourierCoeff f).summable).mul_right ((|τ|⁻¹)^2))
    intro n
    rw [show ‖c n‖ = ‖mFourierCoeff f n‖ * ‖shiftedSymbol ω p τ n‖⁻¹ by
      simp [c,div_eq_mul_inv], mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (sq_le_sq₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (abs_nonneg _))).mpr
      (inv_anti₀ (abs_pos.mpr hτ) (shiftedSymbol_norm_ge ω p τ n))
  let u : TorusL2 d := mFourierBasis.repr.symm ⟨c,memℓp_gen (by simpa using hSummable)⟩
  have hcu (n : d → ℤ) : mFourierCoeff u n = c n := by
    rw [← mFourierBasis_repr,show mFourierBasis.repr u = _ from
      LinearIsometryEquiv.apply_symm_apply mFourierBasis.repr _]
  have hmul (n : d → ℤ) : shiftedSymbol ω p τ n * mFourierCoeff u n = mFourierCoeff f n := by
    rw [hcu,show c n = _ from rfl,mul_div_cancel₀ _ (shiftedSymbol_ne_zero ω p τ hτ n)]
  refine ⟨u,hmul,fun v hv => ?_⟩
  apply mFourierBasis.repr.injective
  ext n
  rw [mFourierBasis_repr,mFourierBasis_repr]
  exact mul_left_cancel₀ (shiftedSymbol_ne_zero ω p τ hτ n) ((hv n).trans (hmul n).symm)


end PeriodicAcoustic.Remark053
