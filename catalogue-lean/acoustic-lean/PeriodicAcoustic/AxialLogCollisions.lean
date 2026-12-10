import PeriodicAcoustic.AxialCollisionDrift
import PeriodicAcoustic.AffineCollisionSet
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Logarithmic stiffness coordinates for the two-phase axial comparison. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

def axialComparisonPhase (j : Fin 3) : Phase := Function.update 0 j Real.pi

/-- The raw rescaled equation uses the material coefficient K + rA and
its principal-part energy. -/
def rawAxialCollisions (A : Field) (j : Fin 3) : Set (ℝ × ℝ) :=
  affineCommonEnergies (axialStiffnessField j) A (Ioi 0) 0 (axialComparisonPhase j)

/-- Time t equals log s, r equals 1/s, and the logarithmic collision
energy includes the positive shift r. -/
def axialLogChart (p : ℝ × ℝ) : ℝ × ℝ := (Real.exp (-p.1), p.2 - Real.exp (-p.1))

def logAxialCollisions (A : Field) (j : Fin 3) : Set (ℝ × ℝ) :=
  axialLogChart ⁻¹' rawAxialCollisions A j

theorem continuous_axialLogChart : Continuous axialLogChart := by
  unfold axialLogChart
  fun_prop

theorem logAxialCollisions_isClosed (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) (j : Fin 3) : IsClosed (logAxialCollisions A j) := by
  let K := axialStiffnessField j
  let hK := axialStiffnessField_bounded j
  let F (s : ℝ) := affineField K A s
  let hF (s : ℝ) := affineField_bounded K A hK hA s
  let O (k : Phase) : Set (ℝ × ℝ) := {p | IsUnit (formPencil (F p.1) (hF p.1) p.2 k)}
  have ho (k : Phase) : IsOpen (O k) := (Units.isOpen (R := formGraph 0 →L[ℂ] formGraph 0)).preimage
    (continuous_parametric_formPencil F hF (continuous_affineField_entry K A hK hA) k)
  have hset : logAxialCollisions A j = axialLogChart ⁻¹' (O 0 ∪ O (axialComparisonPhase j))ᶜ := by
    ext p
    let r := Real.exp (-p.1)
    let E := p.2-r
    have hr : 0 < r := Real.exp_pos _
    have hEll := rescaledAxialField_elliptic A hell hr.le j
    change (r ∈ Ioi 0 ∧ Present (F r) 0 E ∧ Present (F r) (axialComparisonPhase j) E) ↔
      ¬ (IsUnit (formPencil (F r) (hF r) E 0) ∨ IsUnit (formPencil (F r) (hF r) E (axialComparisonPhase j)))
    rw [isUnit_formPencil_iff_omitted _ _ _ (mul_pos hr ha) hEll,
      isUnit_formPencil_iff_omitted _ _ _ (mul_pos hr ha) hEll]
    simp [F, K, hr]
  rw [hset]
  exact ((ho 0).union (ho (axialComparisonPhase j))).isClosed_compl.preimage continuous_axialLogChart

theorem nonneg_logAxial_raw_energy (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) (j : Fin 3) {p : ℝ × ℝ} (hp : p ∈ logAxialCollisions A j) :
    0 ≤ p.2 - Real.exp (-p.1) := by
  exact affineCommonEnergies_nonneg _ A (axialStiffnessField_bounded j) hA
    (fun r hr => ⟨r*a, mul_pos hr ha, rescaledAxialField_elliptic A hell (show 0 < r from hr).le j⟩) 0 (axialComparisonPhase j) _ hp

/-- Condensation survives the logarithmic change of parameter. A countable
projection in the r-coordinate would have a countable image under −log. -/
theorem axialLogChart_condensation (A : Field) (j : Fin 3) {p : ℝ × ℝ}
    (hp : p ∈ collisionCondensation (logAxialCollisions A j)) :
    axialLogChart p ∈ collisionCondensation (rawAxialCollisions A j) := by
  intro U ho hU hc
  let V := axialLogChart ⁻¹' U
  apply hp V (ho.preimage continuous_axialLogChart) hU
  apply (hc.image (-Real.log ·)).mono
  rintro _ ⟨q, ⟨hqV,hqS⟩,rfl⟩
  refine ⟨(axialLogChart q).1, ⟨axialLogChart q, ⟨hqV,hqS⟩, rfl⟩, ?_⟩
  change -Real.log (Real.exp (-q.1)) = q.1
  rw [Real.log_exp, neg_neg]

/-- A short logarithmic time step is at most twice the relative decrease
of the rescaled parameter r. -/
theorem logAxial_step_le (t s : ℝ) (ht : t ≤ s) (hr : Real.exp (-t) / 2 ≤ Real.exp (-s)) :
    s - t ≤ 2 * ((Real.exp (-t) - Real.exp (-s)) / Real.exp (-t)) := by
  let a := Real.exp (-t)
  let b := Real.exp (-s)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hba : b ≤ a := Real.exp_le_exp.mpr (neg_le_neg ht)
  have hratio := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hratio
  change Real.log (Real.exp (-t)) - Real.log (Real.exp (-s)) ≤ a / b - 1 at hratio
  rw [Real.log_exp, Real.log_exp, ← div_self hb.ne', ← sub_div] at hratio
  have hr' : a / 2 ≤ b := hr
  calc
    _ ≤ (a-b) / b := by linarith only [hratio, neg_sub_neg (-t) (-s)]
    _ ≤ (a-b) / (a/2) := div_le_div_of_nonneg_left (sub_nonneg.mpr hba) (half_pos ha) hr'
    _ = _ := by change (a-b) / (a/2) = 2 * ((a-b)/a); ring

end PeriodicAcoustic
