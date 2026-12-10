import PeriodicAcoustic.BalancedComplementFourier
import PeriodicAcoustic.BalancedVelocityReserve
import PeriodicAcoustic.BalancedOverlap
import PeriodicAcoustic.R158OppositePhase

/-! Stationary overlap bounds and the sharp complementary reserve at the balanced crossing. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark158

open Inertia.R159 Class43

attribute [local instance] circleHaarMeasureSpace
open private shiftVector shiftVector_val from PeriodicAcoustic.BalancedPhaseMove
open private etaFloor etaFloor_pos from PeriodicAcoustic.EtaBalancedRayReduction

/-- The exact unused-energy lower bound on the orthogonal complement of the plane waves. -/
def etaBalancedComplementReserve (η : ℝ) : ℝ :=
  4 * Real.pi^2 * min etaBalancedAxialFloor ((1 - η^2) / 2)

private theorem angular_floor_pos {η : ℝ} (hη : |η| < 1) : 0 < (1 - η^2) / 2 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hη
  have hp := mul_pos (sub_pos.mpr hr) (show 0 < 1 + η by linarith only [hl])
  nlinarith only [hp]

theorem etaBalancedComplementReserve_pos {η : ℝ} (hη : |η| < 1) :
    0 < etaBalancedComplementReserve η :=
  mul_pos (by positivity) (lt_min etaBalancedAxialFloor_pos (angular_floor_pos hη))

private theorem weakForm_re_of_normalized_eigen {η E : ℝ} {k : Phase}
    (u : FormVector k) (hu : ‖u.val‖ = 1)
    (he : ∀ v : FormVector k, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val) :
    (weakForm (etaField η) u u).re = E := by
  have hn : (inner ℂ u.val u.val).re = ‖u.val‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u.val).symm
  rw [he u, Complex.re_ofReal_mul, hn, hu, one_pow, mul_one]

theorem etaBalancedVelocity_sq_le_energy (η : ℝ) (hη : |η| < 1)
    (negative : Bool) {k : Phase} (E : ℝ) (u : FormVector k) (hu : ‖u.val‖ = 1)
    (he : ∀ v : FormVector k, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val) :
    ‖etaBalancedVelocity η negative u‖^2 ≤ 8 * E := by
  have h := etaBalancedVelocity_reserve_lower η hη.le negative u
  rw [weakForm_re_of_normalized_eigen u hu he] at h
  have h₀ := mul_nonneg etaBalancedAxialFloor_pos.le (sq_nonneg ‖u.grad 0‖)
  have h₁ := mul_nonneg (angular_floor_pos hη).le (sq_nonneg ‖etaAngularDifference negative u‖)
  linarith only [h,h₀,h₁]

theorem etaBalancedVelocity_complement_reserve (η : ℝ) (hη : |η| < 1)
    (negative : Bool) (b : ℝ) (u : FormVector (etaBalancedPhase negative b))
    (hD : u.val ∈ (etaBalancedPlaneSpace negative)ᗮ) :
    etaBalancedComplementReserve η * ‖u.val‖^2 ≤
      (weakForm (etaField η) u u).re - ‖etaBalancedVelocity η negative u‖^2 / 8 := by
  let m := min etaBalancedAxialFloor ((1 - η^2) / 2)
  have hm : 0 ≤ m := (lt_min etaBalancedAxialFloor_pos (angular_floor_pos hη)).le
  have hF : 4 * Real.pi^2 * ‖u.val‖^2 ≤ ‖u.grad 0‖^2 + ‖etaAngularDifference negative u‖^2 := by
    cases negative <;> simpa [etaAngularDifference, etaBalancedSign] using
      etaBalancedPlaneComplement_fourier_gap _ b u hD
  calc
    _ = m * (4 * Real.pi^2 * ‖u.val‖^2) := by
      unfold etaBalancedComplementReserve
      change 4 * Real.pi^2 * m * ‖u.val‖^2 = _
      ring
    _ ≤ m * (‖u.grad 0‖^2 + ‖etaAngularDifference negative u‖^2) :=
      mul_le_mul_of_nonneg_left hF hm
    _ ≤ etaBalancedAxialFloor * ‖u.grad 0‖^2 +
        (1 - η^2) / 2 * ‖etaAngularDifference negative u‖^2 := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    _ ≤ _ := etaBalancedVelocity_reserve_lower η hη.le negative u


/-- The displaced physical fibre has the stated expectation and exact centered
second moment in a normalized stationary source eigenstate. -/
theorem etaBalancedMove_stationary_moments (η : ℝ) (hη : |η| < 1)
    (negative : Bool) {k : Phase} (h E : ℝ) (u : FormVector k) (hu : ‖u.val‖ = 1)
    (he : ∀ v : FormVector k, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val)
    (hstationary : (inner ℂ u.val (etaBalancedVelocity η negative u)).re = 0) :
    ∃ y : CellL2,
      (u.val,y) ∈ (realFibreOperator (etaField η) (etaField_bounded η)
        (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaBalancedMove negative k h)).graph ∧
      (inner ℂ u.val y).re = E+2*h^2 ∧
      ‖y - ((E+2*h^2 : ℝ) : ℂ) • u.val‖^2 = h^2 * ‖etaBalancedVelocity η negative u‖^2 ∧
      ‖y - ((E+2*h^2 : ℝ) : ℂ) • u.val‖^2 ≤ 8*E*h^2 := by
  let μ := E+2*h^2
  let y := (μ : ℂ) • u.val + (h : ℂ) • etaBalancedVelocity η negative u
  have hcenter : ‖y - (μ : ℂ) • u.val‖^2 = h^2 * ‖etaBalancedVelocity η negative u‖^2 := by
    rw [show y - (μ : ℂ) • u.val = (h : ℂ) • etaBalancedVelocity η negative u from by dsimp [y]; abel,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨y, ?_, ?_, hcenter, ?_⟩
  · apply (realFibreOperator_mem_graph_iff_weak (etaField η) (etaField_bounded η)
      (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) _ _ _).mpr
    exact ⟨shiftVector u, shiftVector_val u, etaBalancedMove_eigen_residual η negative h E u he⟩
  · have hn : (inner ℂ u.val u.val).re = 1 := by
      have hn' : (inner ℂ u.val u.val).re = ‖u.val‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u.val).symm
      rw [hn', hu, one_pow]
    change (inner ℂ u.val ((μ : ℂ) • u.val + (h : ℂ) • etaBalancedVelocity η negative u)).re = μ
    rw [inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hn, hstationary, mul_one, mul_zero, add_zero]
  · rw [hcenter]
    have hV := etaBalancedVelocity_sq_le_energy η hη negative E u hu he
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hV (sq_nonneg h)

theorem etaBalancedMove_singleton_projection_le (η : ℝ) (hη : |η| < 1)
    (negative : Bool) {k : Phase} (h E : ℝ) (hh : h ≠ 0)
    (u : FormVector k) (hu : ‖u.val‖ = 1)
    (he : ∀ v : FormVector k, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val)
    (hstationary : (inner ℂ u.val (etaBalancedVelocity η negative u)).re = 0) :
    ‖realFibreSpectralShellProjection (etaField η) (etaField_bounded η)
      (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaField_symmetric η)
      (etaBalancedMove negative k h) E E u.val‖^2 ≤ 4*E / (4*E + 2*h^2) := by
  have hV := etaBalancedVelocity_sq_le_energy η hη negative E u hu he
  have hE : 0 ≤ E := by linarith only [hV, sq_nonneg ‖etaBalancedVelocity η negative u‖]
  have hh₂ := sq_pos_of_ne_zero hh
  have hb := etaBalancedMove_projection_le_of_variance η hη negative h E E E (8*E*h^2)
    (by linarith only [hh₂]) u hu he hstationary
    (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hV hh₂.le)
  refine hb.trans_eq ?_
  have hd : 0 < 8*E*h^2 + (E + 2*h^2 - E)^2 :=
    add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_pos (by linarith only [hh₂]))
  have hd' : 0 < 4*E + 2*h^2 := by positivity
  apply (div_eq_div_iff hd.ne' hd'.ne').mpr
  ring

/-- The upper estimate holds throughout a closed source window, and the
target projector contains the entire spectrum at or below the upper endpoint. -/
theorem etaBalancedMove_window_projection_le (η : ℝ) (hη : |η| < 1)
    (negative : Bool) {k : Phase} (h L E U : ℝ) (hL : L ≤ E) (hU : E ≤ U)
    (hgap : U - L < 2*h^2) (u : FormVector k) (hu : ‖u.val‖ = 1)
    (he : ∀ v : FormVector k, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val)
    (hstationary : (inner ℂ u.val (etaBalancedVelocity η negative u)).re = 0) :
    ‖realFibreSpectralShellProjection (etaField η) (etaField_bounded η)
      (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaField_symmetric η)
      (etaBalancedMove negative k h) 0 U u.val‖^2 ≤
        (8*U*h^2) / (8*U*h^2 + (2*h^2 - (U - L))^2) := by
  have hV := etaBalancedVelocity_sq_le_energy η hη negative E u hu he
  have hE : 0 ≤ E := by linarith only [hV, sq_nonneg ‖etaBalancedVelocity η negative u‖]
  have hU₀ := hE.trans hU
  have hvar : 0 ≤ 8*U*h^2 := by positivity
  have hgap₀ : 0 < 2*h^2 - (U - L) := sub_pos.mpr hgap
  have hgap₁ : 2*h^2 - (U - L) ≤ E + 2*h^2 - U := by linarith only [hL]
  have hb := etaBalancedMove_projection_le_of_variance η hη negative h E 0 U (8*U*h^2)
    (by linarith only [hgap₀,hgap₁]) u hu he hstationary
    (by
      have hp := mul_le_mul_of_nonneg_right
        (hV.trans (mul_le_mul_of_nonneg_left hU (by norm_num))) (sq_nonneg h)
      simpa only [mul_comm] using hp)
  apply hb.trans
  apply div_le_div_of_nonneg_left hvar (add_pos_of_nonneg_of_pos hvar (sq_pos_of_pos hgap₀))
  exact add_le_add_right ((sq_le_sq₀ hgap₀.le (hgap₀.le.trans hgap₁)).mpr hgap₁) _

theorem etaBalancedMove_opposite (negative : Bool) (b : ℝ) :
    etaBalancedMove negative (etaBalancedPhase negative b) (-2*b) = -etaBalancedPhase negative b := by
  ext j
  fin_cases j <;> cases negative <;> simp [etaBalancedMove, etaBalancedPhase] <;> ring

theorem etaBalanced_stationary_crossing_overlap (η : ℝ) (hη : |η| < 1)
    (negative : Bool) (b E : ℝ) (hE : E = 2*b^2)
    (u : FormVector (etaBalancedPhase negative b)) (hu : ‖u.val‖ = 1)
    (hD : u.val ∈ (etaBalancedPlaneSpace negative)ᗮ)
    (he : ∀ v : FormVector (etaBalancedPhase negative b),
      weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val)
    (hstationary : (inner ℂ u.val (etaBalancedVelocity η negative u)).re = 0) :
    let δ := etaBalancedComplementReserve η
    let weight := ‖realFibreSpectralShellProjection (etaField η) (etaField_bounded η)
      (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaField_symmetric η)
      (-etaBalancedPhase negative b) E E u.val‖^2
    δ ≤ E ∧ ‖∫ x : Cell, (u.val x)^2‖^2 ≤ weight ∧ weight ≤ (E - δ) / (2*E - δ) := by
  let δ := etaBalancedComplementReserve η
  have hr := etaBalancedVelocity_complement_reserve η hη negative b u hD
  rw [hu, one_pow, mul_one, weakForm_re_of_normalized_eigen u hu he] at hr
  have hV : ‖etaBalancedVelocity η negative u‖^2 ≤ 8 * (E - δ) := by linarith only [hr]
  have hδ : δ ≤ E := by linarith only [hV, sq_nonneg ‖etaBalancedVelocity η negative u‖]
  have hEp : 0 < E := (etaBalancedComplementReserve_pos hη).trans_le hδ
  have hhsq : (-2*b)^2 = 2*E := by rw [hE]; ring
  have hhsq_pos : 0 < (-2*b)^2 := by rw [hhsq]; positivity
  refine ⟨hδ, R158.integral_square_norm_sq_le_opposite_shell (etaField η) (etaField_bounded η)
    (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaField_symmetric η)
    (etaBalancedPhase negative b) E u hu he, ?_⟩
  have hb := etaBalancedMove_projection_le_of_variance η hη negative (-2*b) E E E
    (8*(E-δ)*(-2*b)^2) (by linarith only [hhsq_pos]) u hu he hstationary
    (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hV hhsq_pos.le)
  rw [etaBalancedMove_opposite, hhsq] at hb
  refine hb.trans_eq ?_
  change 8*(E-δ)*(2*E) / (8*(E-δ)*(2*E) + (E + 2*(2*E) - E)^2) = (E-δ) / (2*E-δ)
  have hp : 0 ≤ E - δ := sub_nonneg.mpr hδ
  have hd : 0 < 8*(E-δ)*(2*E) + (E + 2*(2*E) - E)^2 := by
    have hgap : 0 < E + 2*(2*E) - E := by linarith only [hEp]
    positivity
  have hd' : 0 < 2*E - δ := by linarith only [hEp,hδ]
  apply (div_eq_div_iff hd.ne' hd'.ne').mpr
  ring


end PeriodicAcoustic.Remark158
