import PeriodicAcoustic.Class50ClosedWindowTransfer

/-! Transfer of any mean-zero omission between the first two zero-axial shells. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class51

open Class49 Class50

attribute [local instance] circleHaarMeasureSpace

private theorem sidePhase_zeroAxialMode_test (u : FormVector sidePhase)
    (n : Index) (hn : n 0 = 0) :
    weakForm tensor.field (modeVector sidePhase n) u =
      (modeWeight sidePhase n : ℂ)*inner ℂ (modeVector sidePhase n).val u.val := by
  rw [← weakForm_mode_left]
  have hg : (modeVector sidePhase n).grad 0 = 0 := by simp [modeVector,momentum,sidePhase,hn]
  apply integral_congr_ae
  have hz : ∀ᵐ x ∂(volume : Measure Cell), ((modeVector sidePhase n).grad 0) x = 0 := by
    rw [hg]
    exact Lp.coeFn_zero ..
  filter_upwards [hz] with x hx
  simp [pairing, Fin.sum_univ_three, field_eq, identityField, hx, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

/-- A weak eigenvector strictly between the two free axial-zero shell levels
has no zero-axial Fourier component. -/
theorem zeroAxialMean_of_sidePhase_between_shells (u : FormVector sidePhase) {E : ℝ}
    (hlo : 2*Real.pi^2 < E) (hhi : E < 10*Real.pi^2)
    (hw : ∀ v, weakForm tensor.field v u = (E : ℂ)*inner ℂ v.val u.val) :
    ZeroAxialMean u.val := by
  intro n hn
  have h := hw (modeVector sidePhase n)
  rw [sidePhase_zeroAxialMode_test u n hn] at h
  change _ * inner ℂ (mFourierBasis n) u.val = _ * inner ℂ (mFourierBasis n) u.val at h
  rw [← HilbertBasis.repr_apply_apply, mFourierBasis_repr] at h
  by_contra hc
  have he := Complex.ofReal_injective (mul_right_cancel₀ hc h)
  rcases zeroAxial_sidePhase_shell n hn with hz | hz <;> linarith only [he, hz, hlo, hhi]

/-- Mean-zero injectivity throughout the Class 51 interval suffices to
omit it at the single real side phase, including both endpoints. -/
theorem sidePhase_not_present_Class51_of_meanZero
    (hMeanZero : ∀ E ∈ Icc ((473/100 : ℝ)*Real.pi^2) ((19/4 : ℝ)*Real.pi^2),
      ∀ u : FormVector sidePhase, ZeroAxialMean u.val → u.val ≠ 0 →
        ¬ ∀ v, weakForm tensor.field v u = (E : ℂ)*inner ℂ v.val u.val) :
    ∀ E ∈ Icc ((473/100 : ℝ)*Real.pi^2) ((19/4 : ℝ)*Real.pi^2),
      ¬ Present tensor.field sidePhase E := by
  intro E hE h
  obtain ⟨u, hu, hw⟩ := h
  have hp : 0 < Real.pi^2 := sq_pos_of_pos Real.pi_pos
  have hlo : 2*Real.pi^2 < E := by linarith only [hE.1, hp]
  have hhi : E < 10*Real.pi^2 := by linarith only [hE.2, hp]
  exact hMeanZero E hE u (zeroAxialMean_of_sidePhase_between_shells u hlo hhi hw) hu hw

end PeriodicAcoustic.Class51
