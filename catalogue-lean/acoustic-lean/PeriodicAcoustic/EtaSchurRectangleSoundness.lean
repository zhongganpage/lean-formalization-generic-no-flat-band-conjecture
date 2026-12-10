import PeriodicAcoustic.EtaPhysicalSchurRectangle
import PeriodicAcoustic.EtaRationalSchurRectangleData

/-! Soundness of the executable rational rectangle checker for the full
physical weak fibres of the literal unmatched tensor. -/

noncomputable section

open Set UnitAddTorus

namespace PeriodicAcoustic.Inertia.R159.EtaSchurRectangleData

attribute [local instance] circleHaarMeasureSpace
open ComplexResidual

theorem corner_cast (c : EtaSchurRectangleData) (i : Fin 4) :
    ((c.corner i).1 : ℝ) = (etaSchurCorner c.box.amplitudeLo c.box.amplitudeHi c.box.energyLo c.box.energyHi i).1 ∧
    ((c.corner i).2 : ℝ) = (etaSchurCorner c.box.amplitudeLo c.box.amplitudeHi c.box.energyLo c.box.energyHi i).2 := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

private theorem corner_cast_pair (c : EtaSchurRectangleData) (i : Fin 4) :
    (((c.corner i).1 : ℝ), ((c.corner i).2 : ℝ)) =
      etaSchurCorner c.box.amplitudeLo c.box.amplitudeHi c.box.energyLo c.box.energyHi i :=
  Prod.ext (c.corner_cast i).1 (c.corner_cast i).2

theorem midpoint_cast (c : EtaSchurRectangleData) :
    (((c.midpoint).1 : ℝ), ((c.midpoint).2 : ℝ)) =
      (((c.box.amplitudeLo : ℝ)+c.box.amplitudeHi)/2, ((c.box.energyLo : ℝ)+c.box.energyHi)/2) := by
  apply Prod.ext <;> simp [midpoint]

private theorem physical_margin (c : EtaSchurRectangleData) (h : c.HasMargin) :
    (Real.sqrt fourierEnergyUnit * (c.leftBound : ℝ)) * (Real.sqrt fourierEnergyUnit * (c.rightBound : ℝ)) <
      fourierEnergyUnit * (c.witness.midpoint.bound : ℝ) - fourierEnergyUnit * (c.deviationBound : ℝ) := by
  have hm : (c.leftBound : ℝ)*(c.rightBound : ℝ) < (c.witness.midpoint.bound : ℝ)-(c.deviationBound : ℝ) := by
    exact_mod_cast h
  calc
    _ = (Real.sqrt fourierEnergyUnit)^2 * ((c.leftBound : ℝ)*(c.rightBound : ℝ)) := by ring
    _ = fourierEnergyUnit * ((c.leftBound : ℝ)*(c.rightBound : ℝ)) := by rw [Real.sq_sqrt fourierEnergyUnit_pos.le]
    _ < _ := by simpa only [mul_sub] using mul_lt_mul_of_pos_left hm fourierEnergyUnit_pos

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
theorem valid_of_passes (c : EtaSchurRectangleData) (hp : c.Passes) : c.box.Valid := by
  obtain ⟨hBounds,hFloor,hMid,hCorners,hMargin⟩ := hp
  have hFS : Disjoint c.exterior c.retained := hBounds.1
  let k := normalizedRationalRealPhase c.box.phase
  let z := phaseWithImaginaryPart k 0
  let R := c.trial.rawRight hFS
  let L := c.trial.rawLeftAdjoint hFS
  let l : ℝ := c.box.amplitudeLo
  let r : ℝ := c.box.amplitudeHi
  let a : ℝ := c.box.energyLo
  let b : ℝ := c.box.energyHi
  let M := ((l+r)/2,(a+b)/2)
  have hq : rationalPhysicalComplexPhase c.q = z := c.q_eq_realPhase
  obtain ⟨W,hW⟩ := c.exists_common_chart hFloor
  have hW' (n : Index) (hn : n ∉ c.retained) : W.weight n = fourierEnergyUnit * (c.weight n : ℝ) :=
    (hW n hn).trans (c.sharp_weight_eq n)
  have hlo (η : ℝ) (hη : η ∈ Icc l r) : RealElliptic (etaField η) (c.floor : ℝ) :=
    (c.elliptic_of_boundsValid hBounds hη).2
  have him (η : ℝ) (_ : η ∈ Icc l r) (x : Cell) : imaginaryPhaseQuadratic (etaField η) 0 x ≤ 0 := by
    simp [imaginaryPhaseQuadratic]
  have hcap : b ≤ (c.cap : ℝ) := Rat.cast_le.mpr hBounds.2.2.2.1
  have hL (i : Fin 4) : ‖etaPhysicalLeft z c.retained W L (etaSchurCorner l r a b i)‖ ≤
      Real.sqrt fourierEnergyUnit * (c.leftBound : ℝ) := by
    have h := c.physical_left_corner_upper hFS W hFloor hW' i (hCorners i).1
    rw [etaRational_physicalLeft_eq_literal,hq] at h
    rw [← c.corner_cast_pair i]
    exact h
  have hR (i : Fin 4) : ‖etaPhysicalRight z c.retained W R (etaSchurCorner l r a b i)‖ ≤
      Real.sqrt fourierEnergyUnit * (c.rightBound : ℝ) := by
    have h := c.physical_right_corner_upper hFS W hFloor hW' i (hCorners i).2.1
    rw [etaRational_physicalRight_eq_literal,hq] at h
    rw [← c.corner_cast_pair i]
    exact h
  have hm (v : EuclideanSpace ℂ c.retained) :
      (fourierEnergyUnit * (c.witness.midpoint.bound : ℝ))*‖v‖ ≤ ‖etaPhysicalEffective z c.retained W R L M v‖ := by
    have h := c.physical_midpoint_lower hFS W hMid v
    rw [etaRational_physicalEffective_eq_literal,hq] at h
    rw [show M = (((c.midpoint).1 : ℝ), ((c.midpoint).2 : ℝ)) from c.midpoint_cast.symm]
    simpa only [etaPhysicalEffective,R,L] using h
  have hd (i : Fin 4) : ‖etaPhysicalEffective z c.retained W R L (etaSchurCorner l r a b i) -
      etaPhysicalEffective z c.retained W R L M‖ ≤ fourierEnergyUnit * (c.deviationBound : ℝ) := by
    have h := c.physical_deviation_corner_upper hFS W i (hCorners i).2.2
    rw [etaRational_physicalEffective_eq_literal,etaRational_physicalEffective_eq_literal,hq] at h
    rw [← c.corner_cast_pair i, show M = (((c.midpoint).1 : ℝ), ((c.midpoint).2 : ℝ)) from c.midpoint_cast.symm]
    simpa only [etaPhysicalEffective,R,L] using h
  have homit := etaField_omitted_on_schur_rectangle c.retained W R L k 0 hlo him hcap hW hL hR hm hd
    (c.physical_margin hMargin)
  intro p hp
  refine ⟨(c.elliptic_of_boundsValid hBounds hp.1).1,?_⟩
  have hz : phaseWithImaginaryPart k 0 = fun j => (k j : ℂ) := by funext j; simp [phaseWithImaginaryPart]
  intro hPresent
  apply homit p.1 hp.1 p.2 hp.2
  rw [hz]
  exact (complexPresent_real_iff _ (etaField_bounded p.1) _ k).mpr hPresent

/-- Every accepting exact certificate proves physical omission at its
recorded rational real phase everywhere on its closed box. -/
theorem valid_of_check (c : EtaSchurRectangleData) (h : c.check = true) : c.box.Valid :=
  c.valid_of_passes ((c.check_iff).mp h)

end PeriodicAcoustic.Inertia.R159.EtaSchurRectangleData
