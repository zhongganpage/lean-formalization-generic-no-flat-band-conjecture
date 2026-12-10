import PeriodicAcoustic.EtaPhysicalSchurAffine

/-! A common weighted exterior chart and fixed trials give a physical
Schur test on a whole amplitude–energy rectangle. The checks are four
corner residual bounds, a midpoint lower bound and four bounds for
the effective difference from the midpoint. -/

noncomputable section

open Set UnitAddTorus ContinuousLinearMap
open scoped Topology

namespace PeriodicAcoustic.Inertia.R159

attribute [local instance] circleHaarMeasureSpace

/-- The order of the four amplitude–energy corners. -/
def etaSchurCorner (l r a b : ℝ) : Fin 4 → ℝ × ℝ := ![(l,a),(l,b),(r,a),(r,b)]

namespace SchurParameterAffine

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : ℝ × ℝ → V}

theorem continuous (hf : SchurParameterAffine f) : Continuous f := by
  obtain ⟨c,u,v,h⟩ := hf
  rw [show f = fun p : ℝ × ℝ => c + (p.1 : ℂ) • u + (p.2 : ℂ) • v from funext h]
  exact (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_const)).add
    ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const)

theorem norm_le_of_corners (hf : SchurParameterAffine f) {l r a b η e M : ℝ}
    (hM : ∀ j, ‖f (etaSchurCorner l r a b j)‖ ≤ M) (hη : η ∈ Icc l r) (he : e ∈ Icc a b) :
    ‖f (η,e)‖ ≤ M := by
  obtain ⟨c,u,v,h⟩ := hf
  have hA (t s : ℝ) : f (t,s) = f (0,s) + (t : ℂ) • u := by
    rw [h (t,s), h (0,s)]
    simp only [Complex.ofReal_zero,zero_smul,add_zero]
    abel
  have hE (t s : ℝ) : f (t,s) = f (t,0) + (s : ℂ) • v := by
    rw [h (t,s), h (t,0)]
    simp
  have hl : ‖f (l,e)‖ ≤ M :=
    (ComplexResidual.norm_at_energy_le_endpoints (fun s => f (l,s)) v (hE l) he).trans (max_le
      (by simpa [etaSchurCorner] using hM 0) (by simpa [etaSchurCorner] using hM 1))
  have hr : ‖f (r,e)‖ ≤ M :=
    (ComplexResidual.norm_at_energy_le_endpoints (fun s => f (r,s)) v (hE r) he).trans (max_le
      (by simpa [etaSchurCorner] using hM 2) (by simpa [etaSchurCorner] using hM 3))
  exact (ComplexResidual.norm_at_energy_le_endpoints (fun t => f (t,e)) u (fun t => hA t e) hη).trans (max_le hl hr)

end SchurParameterAffine

open ComplexResidual

private abbrev exteriorNormedSpace (S : Finset Index) : NormedSpace ℂ (exteriorGraph 0 S) :=
  (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace

private theorem continuous_parameterAffine_opNorm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : ℝ × ℝ → X →L[ℂ] Y) (hf : SchurParameterAffine f) : Continuous (fun p => ‖f p‖) :=
  (SchurParameterAffine.continuous hf).norm

theorem parameter_opNorm_nonnegative {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : X →L[ℂ] Y) : 0 ≤ ‖f‖ := f.opNorm_nonneg

private theorem opNorm_le_of_affine_corners {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : ℝ × ℝ → X →L[ℂ] Y) (hf : SchurParameterAffine f) {l r a b η e M : ℝ}
    (hM : ∀ j, ‖f (etaSchurCorner l r a b j)‖ ≤ M) (hη : η ∈ Icc l r) (he : e ∈ Icc a b) :
    ‖f (η,e)‖ ≤ M := SchurParameterAffine.norm_le_of_corners hf hM hη he

variable (z : Fin 3 → ℂ) (S : Finset Index) (W : ComparableFourierWeight)
  (R L : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S)

section

attribute [local irreducible] etaPhysicalLeft etaPhysicalRight etaPhysicalEffective

set_option maxHeartbeats 700000 in
theorem continuous_etaPhysicalRight_norm : Continuous (fun p => ‖etaPhysicalRight z S W R p‖) :=
  @continuous_parameterAffine_opNorm (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _
    (exteriorNormedSpace S) _ (etaPhysicalRight_affine z S W R)

private theorem etaPhysicalLeft_adjoint_norm (p : ℝ × ℝ) :
    ‖adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S) (etaPhysicalLeft z S W L p)‖ =
      ‖etaPhysicalLeft z S W L p‖ := LinearIsometryEquiv.norm_map _ _

theorem continuous_etaPhysicalLeft_norm : Continuous (fun p => ‖etaPhysicalLeft z S W L p‖) := by
  have h := @continuous_parameterAffine_opNorm (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _
    (exteriorNormedSpace S) _ (etaPhysicalLeftAdjoint_affine z S W L)
  have he : (fun p => ‖adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S)
      (etaPhysicalLeft z S W L p)‖) = (fun p => ‖etaPhysicalLeft z S W L p‖) :=
    funext (etaPhysicalLeft_adjoint_norm z S W L)
  rw [← he]
  exact h

theorem continuous_etaPhysicalEffective : Continuous (etaPhysicalEffective z S W R L) :=
  SchurParameterAffine.continuous (etaPhysicalEffective_affine z S W R L)

set_option maxHeartbeats 1300000 in
private theorem etaPhysical_bounds_of_corner_bounds {l r a b m εL εR d η e : ℝ}
    (hL : ∀ j, ‖etaPhysicalLeft z S W L (etaSchurCorner l r a b j)‖ ≤ εL)
    (hR : ∀ j, ‖etaPhysicalRight z S W R (etaSchurCorner l r a b j)‖ ≤ εR)
    (hm : ∀ v, m*‖v‖ ≤ ‖etaPhysicalEffective z S W R L ((l+r)/2,(a+b)/2) v‖)
    (hd : ∀ j, ‖etaPhysicalEffective z S W R L (etaSchurCorner l r a b j) -
      etaPhysicalEffective z S W R L ((l+r)/2,(a+b)/2)‖ ≤ d)
    (hmargin : εL*εR < m-d) (hη : η ∈ Icc l r) (he : e ∈ Icc a b) :
    (∀ v, (m-d)*‖v‖ ≤ ‖etaPhysicalEffective z S W R L (η,e) v‖) ∧
      ‖etaPhysicalLeft z S W L (η,e)‖ * ‖etaPhysicalRight z S W R (η,e)‖ < m-d := by
  let Γ := etaPhysicalEffective z S W R L
  let ℓ := etaPhysicalLeft z S W L
  let ρ := etaPhysicalRight z S W R
  change (∀ v, (m-d)*‖v‖ ≤ ‖Γ (η,e) v‖) ∧ ‖ℓ (η,e)‖ * ‖ρ (η,e)‖ < m-d
  have hΓ : ‖Γ (η,e) - Γ ((l+r)/2,(a+b)/2)‖ ≤ d :=
    opNorm_le_of_affine_corners (fun p => Γ p - Γ ((l+r)/2,(a+b)/2))
      ((etaPhysicalEffective_affine z S W R L).sub_const (Γ ((l+r)/2,(a+b)/2))) hd hη he
  refine ⟨lower_bound_of_operator_error (Γ ((l+r)/2,(a+b)/2)) (Γ (η,e)) hm hΓ,?_⟩
  have hL' : ‖ℓ (η,e)‖ ≤ εL := by
    rw [← etaPhysicalLeft_adjoint_norm z S W L (η,e)]
    exact @opNorm_le_of_affine_corners (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ (exteriorNormedSpace S)
      _ (etaPhysicalLeftAdjoint_affine z S W L) l r a b η e εL
      (fun j => (etaPhysicalLeft_adjoint_norm z S W L _).le.trans (hL j)) hη he
  have hR' : ‖ρ (η,e)‖ ≤ εR :=
    @opNorm_le_of_affine_corners (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ (exteriorNormedSpace S)
      _ (etaPhysicalRight_affine z S W R) l r a b η e εR hR hη he
  have hL₀ : 0 ≤ ‖ℓ (η,e)‖ := @parameter_opNorm_nonnegative (exteriorGraph 0 S) (EuclideanSpace ℂ S)
    _ (exteriorNormedSpace S) _ _ (ℓ (η,e))
  have hR₀ : 0 ≤ ‖ρ (η,e)‖ := @parameter_opNorm_nonnegative (EuclideanSpace ℂ S) (exteriorGraph 0 S)
    _ _ _ (exteriorNormedSpace S) (ρ (η,e))
  exact (mul_le_mul hL' hR' hR₀ (hL₀.trans hL')).trans_lt hmargin

end

set_option maxHeartbeats 900000 in
/-- The rectangular checks imply the physical per-point Schur criterion
in the fixed chart. In particular the effective lower bound is reduced
by at most the largest of the four corner deviations. -/
theorem etaMassWeightedPasses_of_corner_bounds {l r a b m εL εR d η e : ℝ}
    (hL : ∀ j, ‖etaPhysicalLeft z S W L (etaSchurCorner l r a b j)‖ ≤ εL)
    (hR : ∀ j, ‖etaPhysicalRight z S W R (etaSchurCorner l r a b j)‖ ≤ εR)
    (hm : ∀ v, m*‖v‖ ≤ ‖etaPhysicalEffective z S W R L ((l+r)/2,(a+b)/2) v‖)
    (hd : ∀ j, ‖etaPhysicalEffective z S W R L (etaSchurCorner l r a b j) -
      etaPhysicalEffective z S W R L ((l+r)/2,(a+b)/2)‖ ≤ d)
    (hmargin : εL*εR < m-d) (hη : η ∈ Icc l r) (he : e ∈ Icc a b) :
    MassWeightedPasses (etaField η) (etaField_bounded η) (fourierEnergyUnit * e) z S W
      (weightedRightTrialOfRaw W S R) (weightedLeftTrialOfRaw W S L) (m-d) :=
  etaPhysical_bounds_of_corner_bounds z S W R L hL hR hm hd hmargin hη he

set_option maxHeartbeats 2300000 in
/-- A sharp chart at any common normalized energy cap and a strict physical
corner margin prove omission at the one fixed phase on the entire closed
rectangle. The amplitude varies over real values. -/
theorem etaField_omitted_on_schur_rectangle (k β : Phase) {l r a b floor B cap m εL εR d : ℝ}
    (hEll : ∀ η ∈ Icc l r, RealElliptic (etaField η) floor)
    (hIm : ∀ η ∈ Icc l r, ∀ x, imaginaryPhaseQuadratic (etaField η) β x ≤ B)
    (hCap : b ≤ cap)
    (hW : ∀ n ∉ S, W.weight n = sharpExteriorFourierWeight floor k B (fourierEnergyUnit*cap) n)
    (hL : ∀ j, ‖etaPhysicalLeft (phaseWithImaginaryPart k β) S W L (etaSchurCorner l r a b j)‖ ≤ εL)
    (hR : ∀ j, ‖etaPhysicalRight (phaseWithImaginaryPart k β) S W R (etaSchurCorner l r a b j)‖ ≤ εR)
    (hm : ∀ v, m*‖v‖ ≤ ‖etaPhysicalEffective (phaseWithImaginaryPart k β) S W R L ((l+r)/2,(a+b)/2) v‖)
    (hd : ∀ j, ‖etaPhysicalEffective (phaseWithImaginaryPart k β) S W R L (etaSchurCorner l r a b j) -
      etaPhysicalEffective (phaseWithImaginaryPart k β) S W R L ((l+r)/2,(a+b)/2)‖ ≤ d)
    (hmargin : εL*εR < m-d) :
    ∀ η ∈ Icc l r, ∀ e ∈ Icc a b,
      ¬ ComplexPresent (etaField η) (etaField_bounded η) (fourierEnergyUnit * e) (phaseWithImaginaryPart k β) := by
  intro η hη e he
  have hEnd : fourierEnergyUnit * e ≤ fourierEnergyUnit * cap :=
    mul_le_mul_of_nonneg_left (he.2.trans hCap) fourierEnergyUnit_pos.le
  obtain ⟨D,hD,hInv⟩ := weightedExteriorCompression_inverse_bound W (etaField η) (etaField_bounded η)
    (etaField_symmetric η) (hEll η hη) k β (hIm η hη) hEnd S hW
  exact not_complexPresent_of_massWeightedResidual (etaField η) (etaField_bounded η) _ _ S W D hD hInv
    (weightedRightTrialOfRaw W S R) (weightedLeftTrialOfRaw W S L)
    (etaMassWeightedPasses_of_corner_bounds _ S W R L hL hR hm hd hmargin hη he)

end PeriodicAcoustic.Inertia.R159
