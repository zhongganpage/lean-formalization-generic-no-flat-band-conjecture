import PeriodicAcoustic.MarkedCoordinates
import PeriodicAcoustic.AxialOpticalChart

/-! Descent of smooth one-periodic axial profiles to the physical cell. -/

noncomputable section

open scoped ContDiff

namespace PeriodicAcoustic

private def axialProfileRepresentative (x : Cell) : Phase :=
  Function.surjInv torusProjection_quotient.surjective x

/-- Evaluate a one-periodic profile at a real representative of the first
torus coordinate. The lift identity proves independence of representative. -/
def axialProfile (a : ℝ → ℝ) (x : Cell) : ℝ :=
  a (axialProfileRepresentative x 0)

theorem axialProfile_lift (a : ℝ → ℝ) (hper : Function.Periodic a 1) (y : Phase) :
    axialProfile a (torusProjection y) = a (y 0) := by
  have hx : torusProjection (axialProfileRepresentative (torusProjection y)) = torusProjection y :=
    Function.rightInverse_surjInv _ _
  obtain ⟨n, hn⟩ := integer_translate_of_equal_projection hx
  unfold axialProfile
  rw [hn]
  change a ((n 0 : ℝ) + y 0) = a (y 0)
  simpa only [mul_one, add_comm] using hper.int_mul (n 0) (y 0)

theorem axialProfile_smooth (a : ℝ → ℝ) (hper : Function.Periodic a 1) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (axialProfile a ∘ torusProjection) := by
  have he : axialProfile a ∘ torusProjection = fun y : Phase => a (y 0) := funext (axialProfile_lift a hper)
  rw [he]
  exact ha.comp (contDiff_apply ℝ ℝ 0)

theorem axialProfile_positive (a : ℝ → ℝ) (ha : ∀ t, 0 < a t) (x : Cell) : 0 < axialProfile a x :=
  ha _

theorem axialProfile_optical_balance (a c : ℝ → ℝ) (haper : Function.Periodic a 1)
    (hcper : Function.Periodic c 1) (ha : ∀ t, 0 < a t) (hc : ∀ t, 0 < c t) (x : Cell) :
    axialProfile a x * axialProfile (opticalJacobian a c) x ^ 2 =
      (1 / opticalLength a c ^ 2) * axialProfile c x := by
  obtain ⟨y, rfl⟩ := torusProjection_quotient.surjective x
  rw [axialProfile_lift a haper, axialProfile_lift c hcper,
    axialProfile_lift _ (opticalJacobian_periodic a c haper hcper), opticalJacobian_balance a c _ (ha _) (hc _),
    div_eq_mul_inv, one_div, mul_comm]

end PeriodicAcoustic
