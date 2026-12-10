import PeriodicAcoustic.ComplexSchurCompleteness
import PeriodicAcoustic.ComplexSchurInterval

/-! A strict finite Fourier certificate persists on a positive-width
closed interval around any energy omitted at the fixed complex phase. -/

noncomputable section

open Set UnitAddTorus ContinuousLinearMap

namespace PeriodicAcoustic.ComplexResidual

attribute [local instance] circleHaarMeasureSpace

private theorem continuous_norm_of_energy_affine {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : ℝ → X →L[ℂ] Y) (F M : X →L[ℂ] Y)
    (hf : ∀ E, f E = F + (E : ℂ) • M) : Continuous fun E => ‖f E‖ := by
  simp only [hf]
  exact (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).norm

private theorem exists_halfWidth_of_strict_margin {L R : ℝ → ℝ} (hL : Continuous L) (hR : Continuous R)
    (E inverseBound slope m : ℝ) (hm : L E * inverseBound * R E < m) :
    ∃ d ∈ Ioo (0 : ℝ) 1,
      max (L (E-d)) (L (E+d)) * inverseBound * max (R (E-d)) (R (E+d)) < m - d*slope := by
  let g d := max (L (E-d)) (L (E+d)) * inverseBound * max (R (E-d)) (R (E+d))
  let h d := m - d*slope
  have hc₁ : Continuous (fun d : ℝ => E-d) := continuous_const.sub continuous_id
  have hc₂ : Continuous (fun d : ℝ => E+d) := continuous_const.add continuous_id
  have hg : Continuous g := (((hL.comp hc₁).max (hL.comp hc₂)).mul continuous_const).mul
    ((hR.comp hc₁).max (hR.comp hc₂))
  have hh : Continuous h := continuous_const.sub (continuous_id.mul continuous_const)
  have h₀ : (0 : ℝ) ∈ {d | g d < h d} := by simpa [g,h] using hm
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt hg hh).mem_nhds h₀)
  let d := min (r/2) (1/2)
  have hd : 0 < d := lt_min (half_pos hr) (by norm_num)
  have hdr : d < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hd₁ : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hdBall : d ∈ Metric.ball 0 r := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
  exact ⟨d,⟨hd,hd₁⟩,hsub hdBall⟩

/-- A common finite Fourier trial set and strict endpoint certificate on
the interval centered at `E` with half-width `d`. -/
def HasCenteredFiniteCertificate (A : Field) (hA : BoundedField A) (E : ℝ) (z : Fin 3 → ℂ)
    (S : Finset Index) (c d : ℝ) : Prop :=
    ∃ (F : Finset Index) (XR : lowGraph 0 S →L[ℂ] exteriorGraph 0 S)
      (XL : exteriorGraph 0 S →L[ℂ] lowGraph 0 S) (m : ℝ),
      (∀ v, ExteriorFourierSupported F (XR v)) ∧
      (∀ v, ExteriorFourierSupported F (adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S)
        (F := lowGraph 0 S) XL v)) ∧
      (∀ e ∈ Icc (E-d) (E+d), ComplexCoercive (H := exteriorGraph 0 S)
        (complexExteriorCompression A hA e z S) c) ∧
      (∀ v, m * ‖v‖ ≤ ‖trialEffectiveAt A hA z S XR XL E v‖) ∧
      max ‖leftResidualAt A hA z S XL (E-d)‖ ‖leftResidualAt A hA z S XL (E+d)‖ * c⁻¹ *
        max ‖rightResidualAt A hA z S XR (E-d)‖ ‖rightResidualAt A hA z S XR (E+d)‖ <
        m - d * ‖trialEffectiveAt A hA z S XR XL 1 - trialEffectiveAt A hA z S XR XL 0‖

set_option maxHeartbeats 1800000 in
/-- The centered certificate excludes flat energy throughout its interval. -/
theorem noFlatOn_of_centered_finite_certificate (A : Field) (hA : BoundedField A) (E : ℝ)
    (z : Fin 3 → ℂ) (S : Finset Index) {a c d : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (hc : 0 < c)
    (h : HasCenteredFiniteCertificate A hA E z S c d) : NoFlatOn A (Icc (E-d) (E+d)) := by
  obtain ⟨_,XR,XL,m,_,_,hcoer,hm,hmargin⟩ := h
  have hmid : (E-d+(E+d))/2 = E := by ring
  have hwidth : ((E+d)-(E-d))/2 = d := by ring
  apply noFlatOn_of_coercive_interval_endpoints A hA z S a ha hell XR XL hc hcoer (m := m)
  · rw [hmid]
    exact hm
  · rw [hwidth]
    exact hmargin

set_option maxHeartbeats 5500000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem exists_centered_finite_certificate_of_uniform_coercivity (A : Field) (hA : BoundedField A)
    (E : ℝ) (z : Fin 3 → ℂ) (S : Finset Index) {c : ℝ} (hc : 0 < c)
    (hO : ¬ ComplexPresent A hA E z)
    (hCoer : ∀ e ≤ E+1, ComplexCoercive (H := exteriorGraph 0 S)
      (complexExteriorCompression A hA e z S) c) :
    ∃ d > 0, HasCenteredFiniteCertificate A hA E z S c d := by
  let D := (hCoer E (le_add_of_nonneg_right zero_le_one)).equiv hc
  have hD : D.toContinuousLinearMap = complexExteriorCompression A hA E z S := rfl
  obtain ⟨F,XR,XL,m,hXR,hXL,_,hpass⟩ :=
    exists_finite_trial_with_inverse_bound_of_not_complexPresent A hA E z S hO D hD c⁻¹
  unfold Passes Schur.trialEffective Schur.leftResidual Schur.rightResidual at hpass
  rw [hD] at hpass
  let T := trialEffectiveAt A hA z S XR XL
  let L e := ‖leftResidualAt A hA z S XL e‖
  let Q e := ‖rightResidualAt A hA z S XR e‖
  let slope := ‖T 1 - T 0‖
  change (∀ v, m*‖v‖ ≤ ‖T E v‖) ∧ L E*c⁻¹*Q E < m at hpass
  let nl : NormedSpace ℂ (lowGraph 0 S) := (Submodule.innerProductSpace (lowGraph 0 S)).toNormedSpace
  let ne : NormedSpace ℂ (exteriorGraph 0 S) := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  have hL : Continuous L := @continuous_norm_of_energy_affine _ _ _ ne _ nl
    (leftResidualAt A hA z S XL) _ _ (leftResidualAt_affine A hA z S XL)
  have hQ : Continuous Q := @continuous_norm_of_energy_affine _ _ _ nl _ ne
    (rightResidualAt A hA z S XR) _ _ (rightResidualAt_affine A hA z S XR)
  obtain ⟨d,hd,hm⟩ := exists_halfWidth_of_strict_margin hL hQ E c⁻¹ slope m hpass.2
  have hcoer (e : ℝ) (he : e ∈ Icc (E-d) (E+d)) : ComplexCoercive (H := exteriorGraph 0 S)
      (complexExteriorCompression A hA e z S) c := hCoer e (by linarith only [he.2,hd.2])
  exact ⟨d,hd.1,F,XR,XL,m,hXR,hXL,hcoer,hpass.1,hm⟩

set_option maxHeartbeats 2600000 in
/-- Every omitted energy admits one finite pair of trials certifying a
whole interval with positive width at the same complex phase. -/
theorem exists_finite_interval_certificate_of_not_complexPresent (A : Field) (hA : BoundedField A)
    (E : ℝ) (z : Fin 3 → ℂ) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hO : ¬ ComplexPresent A hA E z) :
    ∃ d > 0, ∃ K : ℕ, HasCenteredFiniteCertificate A hA E z (modeCube K) (a/4) d ∧
      NoFlatOn A (Icc (E-d) (E+d)) := by
  let R := ∑ i, ‖z i‖
  obtain ⟨K,hK⟩ := exists_uniform_complex_exterior_cube A hA a ha hell (E+1) R
  let S := modeCube K
  let c := a/4
  have hc : 0 < c := div_pos ha (by norm_num)
  have hZ (i : Fin 3) : ‖z i‖ ≤ R :=
    Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)
  have hCoer (e : ℝ) (he : e ≤ E+1) : ComplexCoercive (H := exteriorGraph 0 S)
      (complexExteriorCompression A hA e z S) c := by
    intro u
    change _ ≤ (inner ℂ u ((exteriorGraph 0 S).orthogonalProjectionOnto _)).re
    rw [(exteriorGraph 0 S).inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hK z hZ e he u
  obtain ⟨d,hd,hcert⟩ := exists_centered_finite_certificate_of_uniform_coercivity A hA E z S hc hO hCoer
  exact ⟨d,hd,K,hcert,noFlatOn_of_centered_finite_certificate A hA E z S ha hell hc hcert⟩

end PeriodicAcoustic.ComplexResidual
