import PeriodicAcoustic.FixedExteriorCoercivity
import PeriodicAcoustic.Class43CompactFamilyPanel
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Quantitative finite Neumann approximation for the positive exterior
block used in Class 43. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class43

/-- The exact algebraic remainder after retaining powers zero through m. -/
theorem finiteNeumann_remainder {R : Type*} [Ring R] (T X c : R) (hT : IsUnit T)
    (hscale : c*T = 1-X) (m : ℕ) :
    Ring.inverse T-(∑ j ∈ Finset.range (m+1), X^j)*c = X^(m+1)*Ring.inverse T := by
  calc
    _ = (Ring.inverse T-(∑ j ∈ Finset.range (m+1), X^j)*c)*(T*Ring.inverse T) := by
      rw [Ring.mul_inverse_cancel T hT,mul_one]
    _ = ((Ring.inverse T-(∑ j ∈ Finset.range (m+1), X^j)*c)*T)*Ring.inverse T :=
      (mul_assoc _ _ _).symm
    _ = _ := by
      rw [sub_mul,Ring.inverse_mul_cancel T hT,mul_assoc,hscale,geom_sum_mul_neg,sub_sub_cancel]

/-- The operator-norm remainder follows from the exact identity, with
an inverse bound and a bound for the contraction. -/
theorem finiteNeumann_norm_remainder_le {R : Type*} [NormedRing R] (T X c : R)
    (hT : IsUnit T) (hscale : c*T = 1-X) {q b : ℝ}
    (hX : ‖X‖ ≤ q) (hb : ‖Ring.inverse T‖ ≤ b) (m : ℕ) :
    ‖Ring.inverse T-(∑ j ∈ Finset.range (m+1), X^j)*c‖ ≤ b*q^(m+1) := by
  rw [finiteNeumann_remainder T X c hT hscale m]
  have hxPow : ‖X^(m+1)‖ ≤ q^(m+1) :=
    (norm_pow_le' _ (Nat.succ_pos m)).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)
  exact (norm_mul_le _ _).trans (by
    rw [mul_comm b]
    exact mul_le_mul hxPow hb (norm_nonneg _) (pow_nonneg ((norm_nonneg X).trans hX) _))

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The finite approximate inverse uses the positive upper comparison
constant as the scaling. -/
def finiteNeumannInverse (T : H →L[ℂ] H) (Γ : ℝ) (m : ℕ) : H →L[ℂ] H :=
  (∑ j ∈ Finset.range (m+1), (1-Γ⁻¹ • T)^j)*(Γ⁻¹ • 1)

private theorem norm_contraction_of_form_bounds (T : H →L[ℂ] H) (hs : T.IsSymmetric)
    {γ Γ : ℝ} (hγ : 0 < γ) (hγΓ : γ ≤ Γ)
    (hlo : ∀ x : H, γ*‖x‖^2 ≤ (inner ℂ x (T x)).re)
    (hup : ∀ x : H, (inner ℂ x (T x)).re ≤ Γ*‖x‖^2) :
    ‖1-Γ⁻¹ • T‖ ≤ 1-γ/Γ := by
  have hΓ : 0 < Γ := hγ.trans_le hγΓ
  have hq : 0 ≤ 1-γ/Γ := sub_nonneg.mpr ((div_le_one hΓ).mpr hγΓ)
  let X : H →L[ℂ] H := 1-Γ⁻¹ • T
  change ‖X‖ ≤ 1-γ/Γ
  have hX : X.IsSymmetric := by
    change ((1 : H →ₗ[ℂ] H)-(((Γ⁻¹:ℝ):ℂ) • T.toLinearMap)).IsSymmetric
    exact LinearMap.IsSymmetric.id.sub (hs.smul (by simp))
  rw [X.norm_eq_iSup_rayleighQuotient hX]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa [hx,ContinuousLinearMap.rayleighQuotient] using hq
  have hp : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,
    inner_re_symm (𝕜 := ℂ) (X x) x,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hv : (inner ℂ x (X x)).re = ‖x‖^2-Γ⁻¹*(inner ℂ x (T x)).re := by
    change (inner ℂ x (x-((Γ⁻¹:ℝ):ℂ) • T x)).re = _
    rw [inner_sub_right,inner_smul_right,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    rw [← RCLike.re_eq_complex_re,← norm_sq_eq_re_inner]
  have hlo' := mul_le_mul_of_nonneg_left (hlo x) (inv_nonneg.mpr hΓ.le)
  have hup' := mul_le_mul_of_nonneg_left (hup x) (inv_nonneg.mpr hΓ.le)
  have hid : Γ⁻¹ * Γ = 1 := inv_mul_cancel₀ hΓ.ne'
  rw [← mul_assoc,hid,one_mul] at hup'
  rw [RCLike.re_eq_complex_re,hv,abs_of_nonneg (sub_nonneg.mpr hup'),sub_mul,one_mul,div_eq_mul_inv]
  rw [mul_comm γ Γ⁻¹]
  nlinarith only [hlo']

variable [CompleteSpace H]

/-- Under the usual positive form bounds the finite Neumann inverse has
error at most γ⁻¹(1-γ/Γ)^(m+1), as in the Class 43 certificate. -/
theorem finiteNeumannInverse_error (T : H →L[ℂ] H)
    (hs : ∀ x y : H, inner ℂ (T x) y = inner ℂ x (T y))
    {γ Γ : ℝ} (hγ : 0 < γ) (hγΓ : γ ≤ Γ)
    (hlo : ∀ x : H, γ*‖x‖^2 ≤ (inner ℂ x (T x)).re)
    (hup : ∀ x : H, (inner ℂ x (T x)).re ≤ Γ*‖x‖^2) (m : ℕ) :
    ‖Ring.inverse T-finiteNeumannInverse T Γ m‖ ≤ γ⁻¹*(1-γ/Γ)^(m+1) := by
  have hco : ComplexCoercive T γ := hlo
  have hTu := hco.isUnit_operator hγ
  let V := (hco.equiv hγ).symm.toContinuousLinearMap
  have hTV : T*V = 1 := by
    ext x
    exact (hco.equiv hγ).apply_symm_apply x
  have hInv : Ring.inverse T = V := by
    calc
      _ = Ring.inverse T * (T*V) := by rw [hTV,mul_one]
      _ = _ := by rw [← mul_assoc,Ring.inverse_mul_cancel T hTu,one_mul]
  have hnorm : ‖Ring.inverse T‖ ≤ γ⁻¹ := hInv.symm ▸ hco.norm_inverse_le hγ
  have hscale : (Γ⁻¹ • (1 : H →L[ℂ] H))*T = 1-(1-Γ⁻¹ • T) := by
    rw [smul_mul_assoc,one_mul,sub_sub_cancel]
  exact finiteNeumann_norm_remainder_le T (1-Γ⁻¹ • T) (Γ⁻¹ • 1) hTu hscale
    (norm_contraction_of_form_bounds T (fun x y => hs x y) hγ hγΓ hlo hup) hnorm m

end Hilbert

attribute [local instance] circleHaarMeasureSpace
attribute [local instance] graphNormedSpace lowNormedSpace exteriorNormedSpace

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse remainder passes to the actual graph Schur matrix with
an exterior coupling bound given by the square of the full pencil norm. -/
theorem graphSchur_finiteNeumann_error (S : Finset Index) (T : GraphEnd)
    (hs : ∀ x y : exteriorGraph 0 S, inner ℂ (graphExterior S T x) y =
      inner ℂ x (graphExterior S T y)) {γ Γ : ℝ} (hγ : 0 < γ) (hγΓ : γ ≤ Γ)
    (hlo : ∀ x : exteriorGraph 0 S, γ*‖x‖^2 ≤ (inner ℂ x (graphExterior S T x)).re)
    (hup : ∀ x : exteriorGraph 0 S, (inner ℂ x (graphExterior S T x)).re ≤ Γ*‖x‖^2) (m : ℕ) :
    ‖graphSchur S T-graphSchurWithInverse S T
      (finiteNeumannInverse (H := exteriorGraph 0 S) (graphExterior S T) Γ m)‖ ≤
      ‖T‖^2*(γ⁻¹*(1-γ/Γ)^(m+1)) := by
  let U := (lowGraph 0 S).orthogonalProjectionOnto.comp (T.comp (exteriorGraph 0 S).subtypeL)
  let L := (exteriorGraph 0 S).orthogonalProjectionOnto.comp (T.comp (lowGraph 0 S).subtypeL)
  have hproj {K : Submodule ℂ (formGraph 0)} [CompleteSpace K] (x : formGraph 0) :
      ‖K.orthogonalProjectionOnto x‖ ≤ ‖x‖ :=
    (K.orthogonalProjectionOnto.le_opNorm x).trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right K.orthogonalProjectionOnto_norm_le (norm_nonneg x))
  have hU : ‖U‖ ≤ ‖T‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro x
    exact (hproj (T x)).trans (T.le_opNorm x)
  have hL : ‖L‖ ≤ ‖T‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro x
    exact (hproj (T x)).trans (T.le_opNorm x)
  let V := Ring.inverse (graphExterior S T)
  let W := finiteNeumannInverse (H := exteriorGraph 0 S) (graphExterior S T) Γ m
  have hsub : graphSchur S T-graphSchurWithInverse S T W = U.comp ((W-V).comp L) := by
    unfold graphSchur graphSchurWithInverse
    change (_ - U.comp (V.comp L)) - (_ - U.comp (W.comp L)) = U.comp ((W-V).comp L)
    apply ContinuousLinearMap.ext
    intro x
    simp only [sub_apply,ContinuousLinearMap.comp_apply,map_sub]
    abel
  have hNorm : ‖W-V‖ ≤ γ⁻¹*(1-γ/Γ)^(m+1) := by
    rw [norm_sub_rev]
    exact @finiteNeumannInverse_error (exteriorGraph 0 S) _ (Submodule.innerProductSpace _)
      _ (graphExterior S T) (fun x y => hs x y) γ Γ hγ hγΓ hlo hup m
  have hR : 0 ≤ γ⁻¹*(1-γ/Γ)^(m+1) := (norm_nonneg (W-V)).trans hNorm
  rw [hsub]
  calc
    _ ≤ ‖U‖*(‖W-V‖*‖L‖) :=
      (U.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg U))
    _ ≤ ‖T‖*((γ⁻¹*(1-γ/Γ)^(m+1))*‖T‖) :=
      mul_le_mul hU (mul_le_mul hNorm hL (norm_nonneg L) hR) (by positivity) (norm_nonneg T)
    _ = _ := by ring

end PeriodicAcoustic.Class43
