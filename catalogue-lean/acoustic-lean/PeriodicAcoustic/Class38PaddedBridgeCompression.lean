import PeriodicAcoustic.Class38PaddedShellProjection
import PeriodicAcoustic.Class38OuterBridgeEquation

/-! The two opposite bridge entries are adjoints, and their compressed
operator norm is bounded by either off-diagonal entry alone. -/

noncomputable section

open UnitAddTorus Set
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class37 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem axialL2Projection_supported_singleton (r : ℤ) (f : CellL2) :
    AxialL2SupportedOn ({r} : Set ℤ) (axialL2Projection r f) := by
  intro n hn
  rw [axialL2Projection_coeff,ite_eq_right (show n 0 ≠ r from hn)]

private theorem axialBridge_crossNorm_sum_le (f g : CellL2) :
    ‖axialL2Projection 1 f‖*‖axialL2Projection (-1) g‖ +
      ‖axialL2Projection (-1) f‖*‖axialL2Projection 1 g‖ ≤ ‖f‖*‖g‖ := by
  let n (r : ℤ) (u : CellL2) := ‖axialL2Projection r u‖
  have hn (u : CellL2) : n 1 u ^ 2 + n (-1) u ^ 2 ≤ ‖u‖^2 := by
    dsimp only [n]
    rw [← axialPair_normSq u u,← add_apply,← degreeTwoAxialBridgeTrace_eq_sum]
    have h := (degreeTwoAxialBridgeTrace.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right degreeTwoAxialBridgeTrace_norm_le (norm_nonneg u))
    rw [one_mul] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  change n 1 f*n (-1) g+n (-1) f*n 1 g ≤ _
  apply (sq_le_sq₀ (by dsimp only [n]; positivity) (by positivity)).mp
  calc
    _ ≤ (n 1 f^2+n (-1) f^2)*(n 1 g^2+n (-1) g^2) := by
      nlinarith only [sq_nonneg (n 1 f*n 1 g-n (-1) f*n (-1) g)]
    _ ≤ ‖f‖^2*‖g‖^2 := mul_le_mul (hn f) (hn g) (by positivity) (sq_nonneg _)
    _ = (‖f‖*‖g‖)^2 := by ring

/-- A mixed pairing bound with the two row norms also bounds the full
compressed operator, with no factor of two. -/
theorem degreeTwoPaddedShell_compression_opNorm_le_of_cross
    (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ) (Qplus Qminus : CellL2 →L[ℂ] CellL2)
    (hQplus : Qplus.adjoint = Qplus) (hQminus : Qminus.adjoint = Qminus)
    (hK : (degreeTwoAxialBridge α hα τ).adjoint = degreeTwoAxialBridge α hα τ)
    {C : ℝ} (hC : 0 ≤ C) :
    let χ := degreeTwoPaddedShellProjection Qplus Qminus
    let K := degreeTwoAxialBridge α hα τ
    (∀ f g : CellL2,
      ‖inner ℂ (axialL2Projection 1 (χ f)) (K (axialL2Projection (-1) (χ g)))‖ ≤
        C*‖axialL2Projection 1 f‖*‖axialL2Projection (-1) g‖) →
    ‖χ.comp (K.comp χ)‖ ≤ C := by
  dsimp only
  let χ := degreeTwoPaddedShellProjection Qplus Qminus
  let K := degreeTwoAxialBridge α hα τ
  let p (r : ℤ) (f : CellL2) := axialL2Projection r (χ f)
  intro hcross
  have hχ : χ.adjoint = χ := degreeTwoPaddedShellProjection_adjoint _ _ hQplus hQminus
  have hsum (f : CellL2) : χ f = p 1 f+p (-1) f := by
    change χ f = (axialL2Projection 1+axialL2Projection (-1)) (χ f)
    rw [← degreeTwoAxialBridgeTrace_eq_sum,degreeTwoAxialBridgeTrace_degreeTwoPaddedShellProjection]
  have hpp (f g : CellL2) : inner ℂ (p 1 f) (K (p 1 g)) = 0 :=
    bridge_same_half_pairing α hα τ (axialL2Projection_supported_singleton 1 (χ f))
      (axialL2Projection_supported_singleton 1 (χ g)) (Or.inr (by norm_num))
  have hmm (f g : CellL2) : inner ℂ (p (-1) f) (K (p (-1) g)) = 0 :=
    bridge_same_half_pairing α hα τ (axialL2Projection_supported_singleton (-1) (χ f))
      (axialL2Projection_supported_singleton (-1) (χ g)) (Or.inl (by norm_num))
  have hrev (f g : CellL2) : ‖inner ℂ (p (-1) f) (K (p 1 g))‖ =
      ‖inner ℂ (p 1 g) (K (p (-1) f))‖ := by
    have hh := ContinuousLinearMap.adjoint_inner_left K (p 1 g) (p (-1) f)
    rw [show K.adjoint = K from hK] at hh
    rw [← hh,norm_inner_symm]
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hC
  intro x y hx hy
  change (inner ℂ (χ (K (χ x))) y).re ≤ C
  rw [← ContinuousLinearMap.adjoint_inner_right χ (K (χ x)) y,hχ,
    ← RCLike.re_eq_complex_re,inner_re_symm,RCLike.re_eq_complex_re]
  have he (f g : CellL2) : inner ℂ (χ f) (K (χ g)) =
      inner ℂ (p 1 f) (K (p (-1) g))+inner ℂ (p (-1) f) (K (p 1 g)) := by
    rw [hsum f,hsum g,map_add,inner_add_left,inner_add_right,inner_add_right,hpp,hmm,zero_add,add_zero]
  rw [he]
  apply (Complex.re_le_norm _).trans
  refine (norm_add_le _ _).trans ?_
  rw [hrev]
  calc
    _ ≤ C*‖axialL2Projection 1 y‖*‖axialL2Projection (-1) x‖ +
        C*‖axialL2Projection 1 x‖*‖axialL2Projection (-1) y‖ := add_le_add (hcross y x) (hcross x y)
    _ = C*(‖axialL2Projection 1 y‖*‖axialL2Projection (-1) x‖ +
        ‖axialL2Projection (-1) y‖*‖axialL2Projection 1 x‖) := by ring
    _ ≤ C*(‖y‖*‖x‖) := mul_le_mul_of_nonneg_left (axialBridge_crossNorm_sum_le y x) hC
    _ = C := by rw [hx,hy,mul_one,mul_one]

end PeriodicAcoustic.Class38
