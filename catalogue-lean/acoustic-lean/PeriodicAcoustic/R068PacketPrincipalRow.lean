import PeriodicAcoustic.R068PacketResidualBound
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Data.Fin.VecNotation

/-! Physical error of a frozen local second-order differential row on the
common normalized packet, with the exact slotwise principal-symbol term. -/

noncomputable section

open MeasureTheory
open scoped Matrix BigOperators NNReal

namespace PeriodicAcoustic.Remark068

theorem frozen_coefficient_scaledEnvelope_bound (A : LocalPlane → ℂ) {L : ℝ≥0}
    (hA : LipschitzWith L A) (χ : LocalPlane → ℂ) {R r : ℝ}
    (hr : 0 < r) (hSupp : ∀ z, χ z ≠ 0 → ‖z‖ ≤ R)
    (a x : LocalPlane) :
    ‖(A x-A a) * scaledPacketEnvelope χ r a x‖ ≤
      r*((L : ℝ)*R)*‖scaledPacketEnvelope χ r a x‖ := by
  by_cases hn : χ (r⁻¹ • (x-a)) = 0
  · simp [scaledPacketEnvelope,hn]
  · have h := hSupp _ hn
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr] at h
    calc
      ‖(A x-A a)*scaledPacketEnvelope χ r a x‖ =
          ‖A x-A a‖ * ‖scaledPacketEnvelope χ r a x‖ := norm_mul _ _
      _ ≤ ((L : ℝ)*‖x-a‖)*‖scaledPacketEnvelope χ r a x‖ :=
        mul_le_mul_of_nonneg_right (hA.norm_sub_le x a) (norm_nonneg _)
      _ ≤ r*((L : ℝ)*R)*‖scaledPacketEnvelope χ r a x‖ := by
        rw [mul_left_comm r (L : ℝ) R]
        gcongr

def principalPacketProfiles (χ : LocalPlane → ℂ) (v w : LocalPlane) :
    Fin 4 → LocalPlane → ℂ :=
  ![χ, fun x => fderiv ℝ χ x w, fun x => fderiv ℝ χ x v,
    fun x => fderiv ℝ (fun y => fderiv ℝ χ y w) x v]

def principalPacketWeights (L R M νᵥ νw : ℝ) : Fin 4 → ℝ :=
  ![L*R*|νᵥ| *|νw|, M*|νᵥ|, M*|νw|, M]

/-- On the actual modulated packet the local principal row admits the
(r=sqrt h) error bound, with four explicitly derived profiles. -/
theorem packet_principal_row_pointwise (A : LocalPlane → ℂ) {L : ℝ≥0}
    (hA : LipschitzWith L A) {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M)
    (χ : LocalPlane → ℂ) (hχ : Differentiable ℝ χ)
    (a v w : LocalPlane) (ξ : LocalPlane →L[ℝ] ℝ)
    (hχ' : Differentiable ℝ (fun y => fderiv ℝ χ y w))
    {R r : ℝ} (hr : 0 < r) (hOne : r ≤ 1)
    (hSupp : ∀ z, χ z ≠ 0 → ‖z‖ ≤ R) (x : LocalPlane) :
    let U (y : LocalPlane) := packetPlaneWave (r^2) a ξ y * scaledPacketEnvelope χ r a y
    ‖A x * semiclassicalMomentum (r^2) v (semiclassicalMomentum (r^2) w U) x -
      A a*(ξ v : ℂ)*(ξ w : ℂ)*U x‖ ≤
      r * ∑ j, principalPacketWeights L R M (ξ v) (ξ w) j *
        ‖scaledPacketEnvelope (principalPacketProfiles χ v w j) r a x‖ := by
  dsimp only
  let T (f : LocalPlane → ℂ) := scaledPacketEnvelope f r a x
  let χv (y : LocalPlane) := fderiv ℝ χ y v
  let χw (y : LocalPlane) := fderiv ℝ χ y w
  let χvw (y : LocalPlane) := fderiv ℝ χw y v
  let C : ℂ := -Complex.I*(r : ℂ)
  let E := packetPlaneWave (r^2) a ξ x
  have hC : ‖C‖ = r := by
    simp [C,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hDf (f : LocalPlane → ℂ) (hf : Differentiable ℝ f) :
      Differentiable ℝ (scaledPacketEnvelope f r a) := by
    unfold scaledPacketEnvelope
    exact (hf.comp ((differentiable_id.sub_const a).const_smul r⁻¹)).const_smul r⁻¹
  have hDw : DifferentiableAt ℝ (semiclassicalMomentum (r^2) w (scaledPacketEnvelope χ r a)) x := by
    rw [semiclassicalMomentum_scaledEnvelope hr a w χ hχ]
    exact ((hDf χw hχ') x).const_mul _
  have hExpand := semiclassicalMomentum_modulated_twice (pow_ne_zero 2 hr.ne') a ξ v w
    (hDf χ hχ) hDw
  rw [semiclassicalMomentum_scaledEnvelope_twice hr a v w χ hχ hχ',
    semiclassicalMomentum_scaledEnvelope hr a v χ hχ,
    semiclassicalMomentum_scaledEnvelope hr a w χ hχ] at hExpand
  rw [hExpand]
  have he : A x * (E * ((ξ v : ℂ)*(ξ w : ℂ)*T χ + (ξ v : ℂ)*(C*T χw) +
      (ξ w : ℂ)*(C*T χv) + C^2*T χvw)) - A a*(ξ v : ℂ)*(ξ w : ℂ)*(E*T χ) =
      E * (((A x-A a)*T χ)*(ξ v : ℂ)*(ξ w : ℂ) + A x*(ξ v : ℂ)*C*T χw +
        A x*(ξ w : ℂ)*C*T χv + A x*C^2*T χvw) := by ring
  change ‖A x * (E * ((ξ v : ℂ)*(ξ w : ℂ)*T χ + (ξ v : ℂ)*(C*T χw) +
      (ξ w : ℂ)*(C*T χv) + C^2*T χvw)) - A a*(ξ v : ℂ)*(ξ w : ℂ)*(E*T χ)‖ ≤ _
  rw [he,norm_mul,packetPlaneWave_norm,one_mul]
  let f₀ := ((A x-A a)*T χ)*(ξ v : ℂ)*(ξ w : ℂ)
  let f₁ := A x*(ξ v : ℂ)*C*T χw
  let f₂ := A x*(ξ w : ℂ)*C*T χv
  let f₃ := A x*C^2*T χvw
  change ‖f₀+f₁+f₂+f₃‖ ≤ _
  have h₀ : ‖f₀‖ ≤ r*((L : ℝ)*R*|ξ v| *|ξ w|)*‖T χ‖ := by
    unfold f₀
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h := frozen_coefficient_scaledEnvelope_bound A hA χ hr hSupp a x
    change ‖(A x-A a)*T χ‖ ≤ r*((L : ℝ)*R)*‖T χ‖ at h
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (abs_nonneg (ξ v))) (abs_nonneg (ξ w))
    simpa only [norm_mul,mul_assoc,mul_left_comm,mul_comm] using h
  have h₁ : ‖f₁‖ ≤ r*(M*|ξ v|)*‖T χw‖ := by
    unfold f₁
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hC]
    rw [mul_comm r (M*|ξ v|)]
    gcongr
    exact hM x
  have h₂ : ‖f₂‖ ≤ r*(M*|ξ w|)*‖T χv‖ := by
    unfold f₂
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hC]
    rw [mul_comm r (M*|ξ w|)]
    gcongr
    exact hM x
  have h₃ : ‖f₃‖ ≤ r*M*‖T χvw‖ := by
    unfold f₃
    simp only [norm_mul,norm_pow,hC]
    rw [mul_comm r M]
    have hM₀ := (norm_nonneg (A x)).trans (hM x)
    have hScale : r^2 ≤ r := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hOne)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hM x) hScale (sq_nonneg r) hM₀)
      (norm_nonneg _)
  have hSum : ‖f₀+f₁+f₂+f₃‖ ≤ ‖f₀‖+‖f₁‖+‖f₂‖+‖f₃‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  apply hSum.trans
  simp only [Fin.sum_univ_four,principalPacketWeights,principalPacketProfiles,
    Matrix.cons_val,Fin.isValue]
  change _ ≤ r * ((L*R*|ξ v| *|ξ w|)*‖T χ‖ + (M*|ξ v|)*‖T χw‖ +
    (M*|ξ w|)*‖T χv‖ + M*‖T χvw‖)
  simpa only [mul_add,mul_assoc] using add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃

/-- The literal frozen coefficient residual has squared $L^2$ size at
most four times the sum of the four squared profile costs, times $r^2$. -/
theorem packet_principal_row_integral_bound
    (μ : Measure LocalPlane) [μ.IsAddHaarMeasure]
    (A : LocalPlane → ℂ) {L : ℝ≥0}
    (hA : LipschitzWith L A) {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M)
    (χ : LocalPlane → ℂ) (hχ : Differentiable ℝ χ)
    (a v w : LocalPlane) (ξ : LocalPlane →L[ℝ] ℝ)
    (hχ' : Differentiable ℝ (fun y => fderiv ℝ χ y w))
    {R r : ℝ} (hr : 0 < r) (hOne : r ≤ 1) (hR : 0 ≤ R)
    (hSupp : ∀ z, χ z ≠ 0 → ‖z‖ ≤ R)
    (hInt : ∀ j, Integrable (fun x => ‖principalPacketProfiles χ v w j x‖^2) μ) :
    let U (y : LocalPlane) := packetPlaneWave (r^2) a ξ y * scaledPacketEnvelope χ r a y
    let residual (x : LocalPlane) :=
      A x * semiclassicalMomentum (r^2) v (semiclassicalMomentum (r^2) w U) x -
      A a*(ξ v : ℂ)*(ξ w : ℂ)*U x
    AEStronglyMeasurable residual μ →
    (∫ x, ‖residual x‖^2 ∂μ) ≤
      r^2 * 4 * ∑ j, (principalPacketWeights L R M (ξ v) (ξ w) j)^2 *
        (∫ x, ‖principalPacketProfiles χ v w j x‖^2 ∂μ) := by
  intro U residual hMeas
  have hM₀ := (norm_nonneg (A a)).trans (hM a)
  have hWeight (j : Fin 4) : 0 ≤ principalPacketWeights L R M (ξ v) (ξ w) j := by
    fin_cases j <;> simp [principalPacketWeights] <;> positivity
  have h := packet_residual_integral_bound μ (principalPacketProfiles χ v w)
    (principalPacketWeights L R M (ξ v) (ξ w)) hWeight hInt hr a residual hMeas
    (packet_principal_row_pointwise A hA hM χ hχ a v w ξ hχ' hr hOne hSupp)
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using h

end PeriodicAcoustic.Remark068
