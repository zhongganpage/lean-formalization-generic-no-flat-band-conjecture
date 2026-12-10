import PeriodicAcoustic.PhasePeriodicity
import PeriodicAcoustic.FormHilbert

/-! The product rule for a complex Fourier polynomial times an arbitrary
form-domain vector, with derivatives in the convention D = −i∂. -/

noncomputable section

open UnitAddTorus MeasureTheory

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem char_ext {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) :
    f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private def charLinear (r : Index) : CellL2 →ₗ[ℂ] CellL2 where
  toFun := charMul r
  map_add' f g := by
    apply char_ext
    intro n
    rw [charMul_coeff, ← coefficientCLM_apply, map_add, ← coefficientCLM_apply n, map_add]
    simp only [coefficientCLM_apply, charMul_coeff]
  map_smul' c f := by
    apply char_ext
    intro n
    rw [charMul_coeff, ← coefficientCLM_apply, map_smul, ← coefficientCLM_apply n, map_smul]
    simp only [coefficientCLM_apply, charMul_coeff, RingHom.id_apply]

def characterL2Mul (r : Index) : CellL2 →L[ℂ] CellL2 :=
  (charLinear r).mkContinuous 1 (fun f => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [charMul_ae r f] with x hx
    change ‖charMul r f x‖ ≤ _
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (((mFourier r).norm_coe_le_norm x).trans_eq mFourier_norm)
      (norm_nonneg _))

theorem characterL2Mul_ae (r : Index) (f : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), characterL2Mul r f x = mFourier r x * f x := charMul_ae r f

theorem characterL2Mul_coeff (r : Index) (f : CellL2) (n : Index) :
    mFourierCoeff (characterL2Mul r f) n = mFourierCoeff f (n-r) := charMul_coeff r f n

private def charAmbient (k : Phase) (r : Index) : formGraph k →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun t : Option (Fin 3) =>
      t.elim ((characterL2Mul r).comp (formGraphValue k)) (fun j =>
        (characterL2Mul r).comp (formGraphGrad k j) +
        ((2 * Real.pi * r j : ℝ) : ℂ) • (characterL2Mul r).comp (formGraphValue k))))

private theorem charAmbient_val (k : Phase) (r : Index) (u : formGraph k) :
    charAmbient k r u none = characterL2Mul r (formGraphValue k u) := rfl

private theorem charAmbient_grad (k : Phase) (r : Index) (u : formGraph k) (j : Fin 3) :
    charAmbient k r u (some j) = characterL2Mul r (formGraphGrad k j u) +
      ((2*Real.pi*r j : ℝ) : ℂ) • characterL2Mul r (formGraphValue k u) := rfl

/-- Multiplication by a character as a bounded operator on the same form graph. -/
def characterGraphMul (k : Phase) (r : Index) : formGraph k →L[ℂ] formGraph k :=
  (charAmbient k r).codRestrict (formGraph k) (fun u => (mem_formGraph k _).mpr (by
    intro j n
    rw [charAmbient_val, charAmbient_grad, ← coefficientCLM_apply n (_ + _), map_add, map_smul]
    simp only [coefficientCLM_apply, characterL2Mul_coeff, smul_eq_mul]
    have hg : mFourierCoeff (formGraphGrad k j u) (n-r) =
        (momentum k (n-r) j : ℂ) * mFourierCoeff (formGraphValue k u) (n-r) :=
      (mem_formGraph k _).mp u.property j (n-r)
    rw [hg, ← add_mul]
    congr 1
    simp only [momentum, Pi.sub_apply, Int.cast_sub]
    push_cast
    ring))

theorem characterGraphMul_value (k : Phase) (r : Index) (u : formGraph k) :
    formGraphValue k (characterGraphMul k r u) = characterL2Mul r (formGraphValue k u) :=
  charAmbient_val k r u

theorem characterGraphMul_grad (k : Phase) (r : Index) (u : formGraph k) (j : Fin 3) :
    formGraphGrad k j (characterGraphMul k r u) = characterL2Mul r (formGraphGrad k j u) +
      ((2*Real.pi*r j : ℝ) : ℂ) • characterL2Mul r (formGraphValue k u) :=
  charAmbient_grad k r u j

def fourierScalarL2Mul (S : Finset Index) (b : Index → ℂ) : CellL2 →L[ℂ] CellL2 :=
  ∑ r ∈ S, b r • characterL2Mul r

def fourierScalarGraphMul (k : Phase) (S : Finset Index) (b : Index → ℂ) :
    formGraph k →L[ℂ] formGraph k := ∑ r ∈ S, b r • characterGraphMul k r

theorem fourierScalarL2Mul_ae (S : Finset Index) (b : Index → ℂ) (f : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), fourierScalarL2Mul S b f x =
      (∑ r ∈ S, b r * mFourier r x) * f x := by
  have hterm (r : Index) : ∀ᵐ x ∂(volume : Measure Cell), (b r • characterL2Mul r f : CellL2) x =
      b r * mFourier r x * f x := by
    filter_upwards [Lp.coeFn_smul (b r) (characterL2Mul r f), characterL2Mul_ae r f] with x hx hy
    simpa only [Pi.smul_apply, smul_eq_mul, hy, mul_assoc] using hx
  simp only [fourierScalarL2Mul, sum_apply, smul_apply, Finset.sum_mul]
  filter_upwards [Lp.coeFn_finsetSum S (fun r => b r • characterL2Mul r f),
    ae_all_iff.mpr hterm] with x hx hy
  simpa only [Finset.sum_apply, hy] using hx

theorem fourierScalarGraphMul_value (k : Phase) (S : Finset Index) (b : Index → ℂ) (u : formGraph k) :
    formGraphValue k (fourierScalarGraphMul k S b u) = fourierScalarL2Mul S b (formGraphValue k u) := by
  simp only [fourierScalarGraphMul, fourierScalarL2Mul, sum_apply, smul_apply, map_sum, map_smul,
    characterGraphMul_value]

/-- The derivative multiplier has coefficients (2πrⱼ)bᵣ. -/
theorem fourierScalarGraphMul_leibniz (k : Phase) (S : Finset Index) (b : Index → ℂ)
    (u : formGraph k) (j : Fin 3) :
    formGraphGrad k j (fourierScalarGraphMul k S b u) = fourierScalarL2Mul S b (formGraphGrad k j u) +
      fourierScalarL2Mul S (fun r => b r * ((2*Real.pi*r j : ℝ) : ℂ)) (formGraphValue k u) := by
  simp only [fourierScalarGraphMul, fourierScalarL2Mul, sum_apply, smul_apply, map_sum, map_smul,
    characterGraphMul_grad, smul_add, smul_smul, Finset.sum_add_distrib]

end PeriodicAcoustic
