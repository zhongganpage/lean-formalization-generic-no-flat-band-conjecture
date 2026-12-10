import PeriodicAcoustic.Class38LayeredPhysicalCross
import PeriodicAcoustic.Class56BoundaryArithmetic
import PeriodicAcoustic.Class37OuterAxialGap

/-! The exact normalized half-shift momentum identity for a one-hop
Fourier factor. It holds on the physical weak graph. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class56

attribute [local instance] circleHaarMeasureSpace

/-- The half-shifted axial momentum in units of 2π. -/
def halfShiftGraphMomentum : formGraph 0 →L[ℂ] CellL2 :=
  (((2*Real.pi : ℝ) : ℂ)⁻¹) • formGraphGrad 0 0 + (1/2:ℂ) • formGraphValue 0

theorem halfShiftGraphMomentum_coeff (u : formGraph 0) (n : Index) :
    mFourierCoeff (halfShiftGraphMomentum u) n =
      ((n 0 : ℂ)+1/2)*mFourierCoeff (formGraphValue 0 u) n := by
  have hD : mFourierCoeff (formGraphGrad 0 0 u) n =
      (momentum 0 n 0 : ℂ)*mFourierCoeff (formGraphValue 0 u) n :=
    (mem_formGraph 0 u.1).mp u.2 0 n
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← coefficientCLM_apply n,halfShiftGraphMomentum,add_apply,smul_apply,smul_apply,
    map_add,map_smul,map_smul]
  simp only [coefficientCLM_apply,smul_eq_mul,hD,momentum,Pi.zero_apply,add_zero]
  push_cast
  field_simp [hπ]

/-- Multiplication by a Fourier character shifts the normalized
axial momentum by its first integer label. -/
theorem halfShiftGraphMomentum_character (q : Index) (u : formGraph 0) :
    halfShiftGraphMomentum (characterGraphMul 0 q u) =
      characterL2Mul q (halfShiftGraphMomentum u)+(q 0 : ℂ) •
        characterL2Mul q (formGraphValue 0 u) := by
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (((2*Real.pi : ℝ) : ℂ)⁻¹) * ((2*Real.pi*(q 0) : ℝ) : ℂ) = (q 0 : ℂ) := by
    push_cast
    field_simp [hπ]
  unfold halfShiftGraphMomentum
  simp only [add_apply,smul_apply,characterGraphMul_grad,characterGraphMul_value,map_add,
    map_smul,smul_add,smul_smul,hs]
  abel

/-- Multiplication by 1+cχq on physical values and on the weak graph. -/
def characterFactorValue (q : Index) (c : ℂ) : CellL2 →L[ℂ] CellL2 :=
  1+c • characterL2Mul q

def characterFactorGraph (q : Index) (c : ℂ) : formGraph 0 →L[ℂ] formGraph 0 :=
  1+c • characterGraphMul 0 q

theorem characterFactorGraph_value (q : Index) (c : ℂ) (u : formGraph 0) :
    formGraphValue 0 (characterFactorGraph q c u) = characterFactorValue q c (formGraphValue 0 u) := by
  simp only [characterFactorGraph,characterFactorValue,add_apply,one_apply_eq_self,
    smul_apply,map_add,map_smul,characterGraphMul_value]

theorem characterFactorGraph_momentum (q : Index) (c : ℂ) (u : formGraph 0) :
    halfShiftGraphMomentum (characterFactorGraph q c u) =
      characterFactorValue q c (halfShiftGraphMomentum u)+(q 0 : ℂ) •
        (c • characterL2Mul q (formGraphValue 0 u)) := by
  simp only [characterFactorGraph,characterFactorValue,add_apply,one_apply_eq_self,
    smul_apply,map_add,map_smul,halfShiftGraphMomentum_character,smul_add,smul_smul]
  rw [mul_comm c (q 0 : ℂ)]
  abel

private theorem inner_of_unit_characterFactor (q : Index) (c : ℂ) (hc : ‖c‖ = 1) (f : CellL2) :
    (inner ℂ (characterFactorValue q c f) (c • characterL2Mul q f)).re =
      ‖characterFactorValue q c f‖^2/2 := by
  let g := c • characterL2Mul q f
  have hg : ‖g‖ = ‖f‖ := by
    rw [norm_smul,hc,Class38.characterL2Mul_norm_eq,one_mul]
  change (inner ℂ (f+g) g).re = ‖f+g‖^2/2
  have h := norm_add_sq (𝕜 := ℂ) f g
  rw [RCLike.re_eq_complex_re] at h
  rw [inner_add_left,Complex.add_re,← RCLike.re_eq_complex_re,
    ← norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re]
  rw [hg] at h ⊢
  linarith only [h]

/-- The one-hop square has the exact shifted-momentum correction q₀/2.
The real paired quantity is half of the anticommutator on the square. -/
theorem characterFactor_normalized_momentum_identity (q : Index) (c : ℂ)
    (hc : ‖c‖ = 1) (u : formGraph 0) :
    (inner ℂ (characterFactorValue q c (formGraphValue 0 u))
      (characterFactorValue q c (halfShiftGraphMomentum u))).re =
      (inner ℂ (formGraphValue 0 (characterFactorGraph q c u))
        (halfShiftGraphMomentum (characterFactorGraph q c u))).re -
        ((q 0 : ℝ)/2)*‖formGraphValue 0 (characterFactorGraph q c u)‖^2 := by
  rw [characterFactorGraph_value,characterFactorGraph_momentum,inner_add_right,Complex.add_re,
    inner_smul_right,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,
    inner_of_unit_characterFactor q c hc]
  ring

/-- A one-hop factor with a nonnegative axial shift preserves strictly
positive axial support. -/
theorem characterFactor_positiveSupport (q : Index) (c : ℂ) (hq : 0 ≤ q 0) (f : CellL2)
    (hf : Class37.AxialL2SupportedOn (Set.Ioi (0:ℤ)) f) :
    Class37.AxialL2SupportedOn (Set.Ioi (0:ℤ)) (characterFactorValue q c f) := by
  intro n hn
  rw [← coefficientCLM_apply n,characterFactorValue,add_apply,one_apply_eq_self,
    smul_apply,map_add,map_smul]
  simp only [coefficientCLM_apply,smul_eq_mul,characterL2Mul_coeff]
  have h : (n-q) 0 ∉ Set.Ioi (0:ℤ) := by
    change ¬ (0:ℤ) < n 0-q 0
    change ¬ (0:ℤ) < n 0 at hn
    omega
  simp only [hf n hn,hf (n-q) h,mul_zero,add_zero]

end PeriodicAcoustic.Class56
