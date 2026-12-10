import PeriodicAcoustic.Class38LayeredFirstChannelShell
import PeriodicAcoustic.Class38LayeredPhysicalCross

/-! Orthogonal first-channel estimates for a bounded shift on physical
space. The map may retain arbitrary axial and last-direction components. -/

noncomputable section

open Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class37

attribute [local instance] circleHaarMeasureSpace

/-- Summing the squared norms over the first Fourier label gives exactly
the squared norm on physical space. -/
theorem firstChannelL2Projection_norm_hasSum (f : CellL2) :
    HasSum (fun r : ℤ => ‖firstChannelL2Projection r f‖^2) (‖f‖^2) := by
  have h : HasSum (fun n : Index => ‖mFourierCoeff f n‖^2) (‖f‖^2) :=
    (AxialResistance.norm_sq_physical f).symm ▸ hasSum_sq_mFourierCoeff f
  apply (h.tsum_fiberwise (fun n => n 1)).congr_fun
  intro r
  rw [← mass_eq_norm,mass,tsum_subtype ((fun n : Index => n 1) ⁻¹' {r}) (fun n : Index => ‖mFourierCoeff f n‖^2)]
  apply tsum_congr
  intro n
  by_cases hn : n 1 = r <;> simp [firstChannelL2Projection_coeff,Set.indicator,hn]

/-- Multiplication by a first-direction character shifts the corresponding
orthogonal first-channel projection by its exact integer label. -/
theorem firstChannelL2Projection_character_shift (m q : ℤ) (u : CellL2) :
    firstChannelL2Projection (m+q) (characterL2Mul (firstChannelCharacter q) u) =
      characterL2Mul (firstChannelCharacter q) (firstChannelL2Projection m u) := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,mFourierBasis_repr,firstChannelL2Projection_coeff,
    characterL2Mul_coeff,characterL2Mul_coeff,firstChannelL2Projection_coeff]
  have hn : (n-firstChannelCharacter q) 1 = n 1-q := by simp [firstChannelCharacter]
  simp only [hn,sub_eq_iff_eq_add]

/-- A bounded operator moving channel `m` to `m+q` has the same uniform
norm bound as its individual orthogonal channel blocks. -/
theorem opNorm_le_of_firstChannel_shift_bound (T : CellL2 →L[ℂ] CellL2) (q : ℤ) {C : ℝ}
    (hC : 0 ≤ C)
    (hmove : ∀ m u, firstChannelL2Projection (m+q) (T u) = T (firstChannelL2Projection m u))
    (hT : ∀ m u, ‖T (firstChannelL2Projection m u)‖ ≤ C*‖firstChannelL2Projection m u‖) :
    ‖T‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  have hu := firstChannelL2Projection_norm_hasSum u
  have hT' : HasSum (fun m : ℤ => ‖firstChannelL2Projection (m+q) (T u)‖^2) (‖T u‖^2) := by
    simpa only [Function.comp_def,Equiv.coe_addRight] using
      (Equiv.addRight q).hasSum_iff.mpr (firstChannelL2Projection_norm_hasSum (T u))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow,← hT'.tsum_eq,← hu.tsum_eq,← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ hT'.summable (hu.summable.mul_left (C^2))
  intro m
  rw [hmove,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hT m u) 2

/-- A bound on the cross pairing between one input channel and its output
channel also bounds the norm of the complete physical shift. -/
theorem opNorm_le_of_firstChannel_shift_pairing (T : CellL2 →L[ℂ] CellL2) (q : ℤ) {C : ℝ}
    (hC : 0 ≤ C)
    (hmove : ∀ m u, firstChannelL2Projection (m+q) (T u) = T (firstChannelL2Projection m u))
    (hpair : ∀ m u v,
      ‖inner ℂ (firstChannelL2Projection (m+q) v) (T (firstChannelL2Projection m u))‖ ≤
        C*‖firstChannelL2Projection (m+q) v‖*‖firstChannelL2Projection m u‖) :
    ‖T‖ ≤ C := by
  apply opNorm_le_of_firstChannel_shift_bound T q hC hmove
  intro m u
  let z := T (firstChannelL2Projection m u)
  have hfix : firstChannelL2Projection (m+q) z = z := by
    dsimp only [z]
    rw [hmove,firstChannelL2Projection_idempotent]
  have hz := hpair m u z
  rw [hfix] at hz
  change ‖inner ℂ z z‖ ≤ C*‖z‖*‖firstChannelL2Projection m u‖ at hz
  rw [inner_self_eq_norm_sq_to_K,norm_pow] at hz
  change ‖(‖z‖ : ℂ)‖^2 ≤ _ at hz
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] at hz
  by_cases hz₀ : z = 0
  · change ‖z‖ ≤ _
    rw [hz₀,norm_zero]
    positivity
  · apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hz₀)).mp
    change ‖z‖*‖z‖ ≤ ‖z‖*(C*‖firstChannelL2Projection m u‖)
    calc
      _ ≤ C*‖z‖*‖firstChannelL2Projection m u‖ := by simpa only [pow_two] using hz
      _ = _ := by ring

/-- Compress one character shift between two possibly different shells.
The shell operators and the layered multiplier preserve first channels. -/
theorem opNorm_layeredFirstChannel_sandwich_le
    (P Q B : CellL2 →L[ℂ] CellL2) (q : ℤ) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ m u, firstChannelL2Projection m (P u) = P (firstChannelL2Projection m u))
    (hQ : ∀ m u, firstChannelL2Projection m (Q u) = Q (firstChannelL2Projection m u))
    (hB : ∀ m u, firstChannelL2Projection m (B u) = B (firstChannelL2Projection m u))
    (hPsym : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (hPn : ‖P‖ ≤ 1) (hQn : ‖Q‖ ≤ 1)
    (hpair : ∀ m u v,
      ‖inner ℂ (P (firstChannelL2Projection (m+q) v))
        (B (characterL2Mul (firstChannelCharacter q) (Q (firstChannelL2Projection m u))))‖ ≤
        C*‖P (firstChannelL2Projection (m+q) v)‖*‖Q (firstChannelL2Projection m u)‖) :
    ‖P.comp (B.comp ((characterL2Mul (firstChannelCharacter q)).comp Q))‖ ≤ C := by
  apply opNorm_le_of_firstChannel_shift_pairing _ q hC
  · intro m u
    simp only [ContinuousLinearMap.comp_apply,hP,hB,firstChannelL2Projection_character_shift,hQ]
  · intro m u v
    simp only [ContinuousLinearMap.comp_apply,← hPsym]
    refine (hpair m u v).trans ?_
    have hPu := (P.le_opNorm (firstChannelL2Projection (m+q) v)).trans
      (mul_le_mul_of_nonneg_right hPn (norm_nonneg _))
    have hQu := (Q.le_opNorm (firstChannelL2Projection m u)).trans
      (mul_le_mul_of_nonneg_right hQn (norm_nonneg _))
    rw [one_mul] at hPu hQu
    exact mul_le_mul (mul_le_mul_of_nonneg_left hPu hC) hQu (norm_nonneg _) (by positivity)

end PeriodicAcoustic.Class38
