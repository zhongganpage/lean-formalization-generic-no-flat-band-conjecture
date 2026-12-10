import PeriodicAcoustic.R068PacketPrincipalRow

/-! Lower-order rows and finite summation in the physical packet bound. -/

noncomputable section

open MeasureTheory Filter
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Remark068

def lowerPacketProfiles (χ : LocalPlane → ℂ) (v : LocalPlane) :
    Fin 2 → LocalPlane → ℂ :=
  ![χ, fun x => fderiv ℝ χ x v]

def lowerPacketWeights (B₀ C₀ ν : ℝ) : Fin 2 → ℝ :=
  ![B₀*|ν|+C₀, B₀]

theorem packet_lower_rows_pointwise (B C : LocalPlane → ℂ)
    {B₀ C₀ : ℝ} (hB : ∀ x, ‖B x‖ ≤ B₀) (hC : ∀ x, ‖C x‖ ≤ C₀)
    (χ : LocalPlane → ℂ) (hχ : Differentiable ℝ χ) (a v : LocalPlane)
    (ξ : LocalPlane →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) (hOne : r ≤ 1) (x : LocalPlane) :
    let U (y : LocalPlane) := packetPlaneWave (r^2) a ξ y * scaledPacketEnvelope χ r a y
    ‖(r^2 : ℝ) * B x * semiclassicalMomentum (r^2) v U x + (r^4 : ℝ)*C x*U x‖ ≤
      r * ∑ j, lowerPacketWeights B₀ C₀ (ξ v) j *
        ‖scaledPacketEnvelope (lowerPacketProfiles χ v j) r a x‖ := by
  dsimp only
  let T := scaledPacketEnvelope χ r a x
  let S := scaledPacketEnvelope (fun y => fderiv ℝ χ y v) r a x
  let c : ℂ := -Complex.I*(r : ℂ)
  let E := packetPlaneWave (r^2) a ξ x
  have hc : ‖c‖ = r := by
    simp [c,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hDiff : Differentiable ℝ (scaledPacketEnvelope χ r a) := by
    unfold scaledPacketEnvelope
    exact (hχ.comp ((differentiable_id.sub_const a).const_smul r⁻¹)).const_smul r⁻¹
  rw [semiclassicalMomentum_modulated (pow_ne_zero 2 hr.ne') a ξ v (hDiff x),
    semiclassicalMomentum_scaledEnvelope hr a v χ hχ]
  let f₀ := (r^2 : ℝ) * B x * (ξ v : ℂ) * T
  let f₁ := (r^2 : ℝ) * B x * c * S
  let f₂ := (r^4 : ℝ) * C x * T
  have he : (r^2 : ℝ) * B x * (E*((ξ v : ℂ)*T+c*S)) +
      (r^4 : ℝ)* C x * (E*T) = E*(f₀+f₁+f₂) := by
    dsimp only [f₀,f₁,f₂]
    ring
  change ‖(r^2 : ℝ) * B x * (E*((ξ v : ℂ)*T+c*S)) +
      (r^4 : ℝ)* C x * (E*T)‖ ≤ _
  rw [he,norm_mul,packetPlaneWave_norm,one_mul]
  have hB₀ := (norm_nonneg (B x)).trans (hB x)
  have hC₀ := (norm_nonneg (C x)).trans (hC x)
  have hSq : r^2 ≤ r := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hOne)]
  have hFourth : r^4 ≤ r := by
    calc
      r^4 = r^2*r^2 := by ring
      _ ≤ r^2*1 := mul_le_mul_of_nonneg_left (hSq.trans hOne) (sq_nonneg _)
      _ ≤ r := by rw [mul_one]; exact hSq
  have h₀ : ‖f₀‖ ≤ (r*B₀*|ξ v|)*‖T‖ := by
    unfold f₀
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
    gcongr
    exact hB x
  have h₁ : ‖f₁‖ ≤ r*B₀*‖S‖ := by
    unfold f₁
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r),hc]
    have hR : (r^2 * ‖B x‖) * r ≤ r*B₀ := by
      calc
        _ ≤ (r^2 * ‖B x‖)*1 := mul_le_mul_of_nonneg_left hOne (by positivity)
        _ ≤ r*B₀ := by rw [mul_one]; exact mul_le_mul hSq (hB x) (norm_nonneg _) hr.le
    exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
  have h₂ : ‖f₂‖ ≤ r*C₀*‖T‖ := by
    unfold f₂
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr.le 4)]
    gcongr
    exact hC x
  have hAll : ‖f₀+f₁+f₂‖ ≤ (r*B₀*|ξ v|)*‖T‖ + r*B₀*‖S‖ + r*C₀*‖T‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₀ h₁)) h₂)
  apply hAll.trans
  simp only [Fin.sum_univ_two,lowerPacketWeights,lowerPacketProfiles,Matrix.cons_val,Fin.isValue]
  change _ ≤ r * ((B₀*|ξ v|+C₀)*‖T‖ + B₀*‖S‖)
  ring_nf
  exact le_rfl

theorem packet_lower_rows_integral_bound (μ : Measure LocalPlane) [μ.IsAddHaarMeasure]
    (B C : LocalPlane → ℂ) {B₀ C₀ : ℝ} (hB : ∀ x, ‖B x‖ ≤ B₀) (hC : ∀ x, ‖C x‖ ≤ C₀)
    (χ : LocalPlane → ℂ) (hχ : Differentiable ℝ χ) (a v : LocalPlane)
    (ξ : LocalPlane →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) (hOne : r ≤ 1)
    (hInt : ∀ j, Integrable (fun x => ‖lowerPacketProfiles χ v j x‖^2) μ) :
    let U (y : LocalPlane) := packetPlaneWave (r^2) a ξ y * scaledPacketEnvelope χ r a y
    let residual (x : LocalPlane) :=
      (r^2 : ℝ) * B x * semiclassicalMomentum (r^2) v U x + (r^4 : ℝ) * C x * U x
    AEStronglyMeasurable residual μ →
    (∫ x, ‖residual x‖^2 ∂μ) ≤
      r^2 * 2 * ∑ j, (lowerPacketWeights B₀ C₀ (ξ v) j)^2 *
        (∫ x, ‖lowerPacketProfiles χ v j x‖^2 ∂μ) := by
  intro U residual hMeas
  have hB₀ := (norm_nonneg (B a)).trans (hB a)
  have hC₀ := (norm_nonneg (C a)).trans (hC a)
  have hWeight (j : Fin 2) : 0 ≤ lowerPacketWeights B₀ C₀ (ξ v) j := by
    fin_cases j <;> simp [lowerPacketWeights] <;> positivity
  have h := packet_residual_integral_bound μ (lowerPacketProfiles χ v)
    (lowerPacketWeights B₀ C₀ (ξ v)) hWeight hInt hr a residual hMeas
    (packet_lower_rows_pointwise B C hB hC χ hχ a v ξ hr hOne)
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using h

/-- Summing the physical principal and lower-order rows preserves the
squared (O(h)) estimate in a fixed finite coordinate differential pencil. -/
theorem finite_packet_rows_integral_bound {ι : Type*} [Fintype ι]
    (μ : Measure LocalPlane) (g : ι → LocalPlane → ℂ) (C : ι → ℝ) {h : ℝ}
    (hMeas : ∀ j, AEStronglyMeasurable (g j) μ)
    (hInt : ∀ j, Integrable (fun x => ‖g j x‖^2) μ)
    (hRow : ∀ j, (∫ x, ‖g j x‖^2 ∂μ) ≤ h*C j) :
    (∫ x, ‖∑ j, g j x‖^2 ∂μ) ≤ h*(Fintype.card ι : ℝ)*∑ j, C j := by
  let T (x : LocalPlane) := (Fintype.card ι : ℝ)*∑ j, ‖g j x‖^2
  have hT : Integrable T μ :=
    (integrable_finsetSum Finset.univ (fun j _ => hInt j)).const_mul _
  have hPt (x : LocalPlane) : ‖∑ j, g j x‖^2 ≤ T x := by
    have hNorm : ‖∑ j, g j x‖ ≤ ∑ j, ‖g j x‖ := norm_sum_le _ _
    have h := (sq_le_sq₀ (norm_nonneg _)
      (Finset.sum_nonneg fun j _ => norm_nonneg (g j x))).mpr hNorm
    have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖g j x‖)
    exact h.trans (by simpa only [T,Finset.card_univ] using hc)
  have hIntSum : Integrable (fun x => ‖∑ j, g j x‖^2) μ := hT.mono'
    ((Finset.aestronglyMeasurable_fun_sum Finset.univ (fun j _ => hMeas j)).norm.pow 2)
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPt x)
  have hBound := integral_mono hIntSum hT hPt
  change _ ≤ ∫ x, (Fintype.card ι : ℝ)*∑ j, ‖g j x‖^2 ∂μ at hBound
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun j _ => hInt j)] at hBound
  refine hBound.trans ?_
  have hRowSum : (∑ j, ∫ x, ‖g j x‖^2 ∂μ) ≤ h*∑ j, C j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hRow j
  rw [mul_comm h (Fintype.card ι : ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hRowSum (Nat.cast_nonneg (Fintype.card ι))

end PeriodicAcoustic.Remark068
