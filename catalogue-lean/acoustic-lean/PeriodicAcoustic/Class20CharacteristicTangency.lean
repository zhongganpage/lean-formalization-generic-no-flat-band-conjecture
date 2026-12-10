import PeriodicAcoustic.Class20CharacteristicOval
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A nonzero tangent to the actual characteristic oval is
transverse to its radial line and carries positive curvature. -/

noncomputable section

open Filter Set
open scoped Topology

namespace PeriodicAcoustic.Class20

/-- Euler's identity in the radial direction for the averaged optical
norm. -/
theorem averagedTransverseNorm_fderiv_radial (a b c : ℝ → ℝ) (x : ℝ × ℝ)
    {L : (ℝ × ℝ) →L[ℝ] ℝ} (hL : HasFDerivAt (averagedTransverseNorm a b c) L x) :
    L x = averagedTransverseNorm a b c x := by
  let f := averagedTransverseNorm a b c
  have hLine : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hAt : HasFDerivAt f L ((fun t : ℝ => t • x) 1) := by
    simpa only [one_smul] using hL
  have hD : HasDerivAt (fun t : ℝ => f (t • x)) (L x) 1 := by
    simpa only [Function.comp_def] using HasFDerivAt.comp_hasDerivAt 1 hAt hLine
  have hf : HasDerivAt (fun t : ℝ => t*f x) (f x) 1 := by
    simpa only [id_eq,one_mul] using (hasDerivAt_id (1 : ℝ)).mul_const (f x)
  have hEq : (fun t : ℝ => f (t • x)) =ᶠ[𝓝 1] (fun t => t*f x) := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact averagedTransverseNorm_smul_nonneg a b c x ht.le
  exact (hD.congr_of_eventuallyEq hEq.symm).unique hf

private theorem exists_smul_of_cross_eq_zero {x u : ℝ × ℝ} (hx : x ≠ 0)
    (hCross : x.1*u.2-x.2*u.1 = 0) : ∃ l : ℝ, u = l • x := by
  by_cases h1 : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun h => hx (Prod.ext h1 h)
    have hu : u.1 = 0 := by
      have h : x.2*u.1 = 0 := by rw [h1,zero_mul,zero_sub,neg_eq_zero] at hCross; exact hCross
      exact (mul_eq_zero.mp h).resolve_left h2
    refine ⟨u.2/x.2,Prod.ext ?_ ?_⟩
    · change u.1 = (u.2/x.2)*x.1
      rw [hu,h1,mul_zero]
    · change u.2 = (u.2/x.2)*x.2
      field_simp [h2]
  · refine ⟨u.1/x.1,Prod.ext ?_ ?_⟩
    · change u.1 = (u.1/x.1)*x.1
      field_simp [h1]
    · change u.2 = (u.1/x.1)*x.2
      field_simp [h1]
      linarith

/-- Every nonzero tangent to the characteristic level set has a
nonzero determinant with the radial direction. -/
theorem characteristicOval_tangent_cross_ne (a b c : ℝ → ℝ) {x u : ℝ × ℝ}
    (hx : x ≠ 0) (hu : u ≠ 0) (hLevel : averagedTransverseNorm a b c x = 1)
    {L : (ℝ × ℝ) →L[ℝ] ℝ} (hL : HasFDerivAt (averagedTransverseNorm a b c) L x)
    (hTangent : L u = 0) :
    x.1*u.2-x.2*u.1 ≠ 0 := by
  intro hCross
  obtain ⟨l,hl⟩ := exists_smul_of_cross_eq_zero hx hCross
  have hRad := (averagedTransverseNorm_fderiv_radial a b c x hL).trans hLevel
  rw [hl,map_smul,hRad,smul_eq_mul,mul_one] at hTangent
  exact hu (hl.trans (by rw [hTangent,zero_smul]))

/-- The tangential direction at a potential divisor zero has a
strictly positive derivative of the directional optical derivative. -/
theorem characteristicOval_tangent_curvature_pos (a b c : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hElliptic : ∀ t (y : ℝ × ℝ), y ≠ 0 → 0 < transverseQuadratic (a t) (b t) (c t) y)
    {x u : ℝ × ℝ} (hx : x ≠ 0) (hu : u ≠ 0) (hLevel : averagedTransverseNorm a b c x = 1)
    {L : (ℝ × ℝ) →L[ℝ] ℝ} (hL : HasFDerivAt (averagedTransverseNorm a b c) L x)
    (hTangent : L u = 0) {D M : ℝ} (hD : 0 < D)
    (hDet : ∀ t ∈ Icc (0 : ℝ) 1, D ≤ a t*c t-(b t)^2)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, transverseQuadratic (a t) (b t) (c t) x ≤ M) :
    0 < deriv (deriv (fun t : ℝ => averagedTransverseNorm a b c (x+t • u))) 0 := by
  have hCross := characteristicOval_tangent_cross_ne a b c hx hu hLevel hL hTangent
  obtain ⟨hPos,hBound⟩ := averagedTransverseNorm_line_secondDerivative_lower a b c ha hb hc
    hElliptic hx hD (abs_pos.mpr hCross) hDet hM le_rfl
  exact hPos.trans_le hBound

end PeriodicAcoustic.Class20
