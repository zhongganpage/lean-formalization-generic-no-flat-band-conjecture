import PeriodicAcoustic.RationalSchurPoint
import PeriodicAcoustic.RationalSchurSlope
import PeriodicAcoustic.MassWeightedRawAffine

/-! Exact rational Schur certificates on closed normalized energy intervals. -/

noncomputable section

open Set Matrix UnitAddTorus ContinuousLinearMap
open scoped Matrix BigOperators

namespace PeriodicAcoustic.RationalTrigTensor

attribute [local instance] circleHaarMeasureSpace

open ComplexResidual

/-- A finite exterior floor, four endpoint upper bounds, one midpoint
lower bound and one upper bound for the exact trial slope. -/
structure SchurIntervalWitness (S : Finset Index) where
  cubeRadius : ℕ
  phaseBound : ℚ
  leftLo : GaussianGramWitness S
  leftHi : GaussianGramWitness S
  rightLo : GaussianGramWitness S
  rightHi : GaussianGramWitness S
  midpoint : GaussianGramWitness S
  slope : GaussianGramWitness S

private theorem interval_opNorm_le_endpoints {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : ℝ → U →L[ℂ] V) (haff : ∀ e, f e = f 0 + (e : ℂ) • (f 1 - f 0))
    {l h e : ℝ} (he : e ∈ Icc l h) :
    ‖f e‖ ≤ max ‖f l‖ ‖f h‖ :=
  norm_at_energy_le_endpoints f (f 1 - f 0) haff he

private theorem interval_opNorm_nonneg {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : U →L[ℂ] V) : 0 ≤ ‖f‖ := f.opNorm_nonneg

private theorem scaled_operator_affine {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : ℝ → U →L[ℂ] V) (haff : ∀ e, f e = f 0 + (e : ℂ) • (f 1 - f 0))
    (C t : ℝ) : f (C*t) = f (C*0) + (t : ℂ) • (f (C*1) - f (C*0)) := by
  simpa only [mul_zero,mul_one] using affine_energy_scale f haff C t

set_option maxHeartbeats 3200000 in
/-- The exact rational checks exclude every energy in the closed interval
from the specified complex fibre. -/
theorem not_complexPresent_on_of_schurIntervalWitness
    (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (a upper lo hi : ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurIntervalWitness S)
    (hFS : Disjoint F S) (hlohi : lo ≤ hi)
    (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i*v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    (hfloor : rationalExteriorFloorPasses a upper hi (fun j => (q j).re) (fun j => (q j).im)
      S c.cubeRadius c.phaseBound = true)
    (hEndpoints :
      let W (n : A.schurExteriorRows S F) :=
        (rationalSharpExteriorWeight a upper hi (fun j => (q j).re) (fun j => (q j).im) n.1)⁻¹
      c.leftLo.passesUpper (A.leftSchurResidual q lo X (A.schurExteriorRows S F))ᴴ (fun _ => 1) W = true ∧
      c.leftHi.passesUpper (A.leftSchurResidual q hi X (A.schurExteriorRows S F))ᴴ (fun _ => 1) W = true ∧
      c.rightLo.passesUpper (A.rightSchurResidual q lo X (A.schurExteriorRows S F)) (fun _ => 1) W = true ∧
      c.rightHi.passesUpper (A.rightSchurResidual q hi X (A.schurExteriorRows S F)) (fun _ => 1) W = true)
    (hMid : c.midpoint.passesLower (A.trialSchurMatrix q ((lo+hi)/2) X) (fun _ => 1) (fun _ => 1) = true)
    (hSlope : c.slope.passesUpper (A.trialSchurSlope q X) (fun _ => 1) (fun _ => 1) = true)
    (hMargin : max c.leftLo.bound c.leftHi.bound * max c.rightLo.bound c.rightHi.bound <
      c.midpoint.bound - ((hi-lo)/2)*c.slope.bound) :
    ∀ E ∈ Icc (fourierEnergyUnit*(lo : ℝ)) (fourierEnergyUnit*(hi : ℝ)),
      ¬ ComplexPresent A.toTrig.field A.toTrig.boundedField E (rationalPhysicalComplexPhase q) := by
  let k j := (q j).re
  let b j := (q j).im
  let kr := physicalPhase (fun j => (k j : ℝ))
  let bi := physicalPhase (fun j => (b j : ℝ))
  let B := (upper : ℝ) * ∑ j, (bi j)^2
  let w (n : Index) := rationalSharpExteriorWeight a upper hi k b n
  let C := fourierEnergyUnit
  have hC : 0 < C := fourierEnergyUnit_pos
  obtain ⟨hLlo,hLhi,hRlo,hRhi⟩ := hEndpoints
  obtain ⟨ha,hw⟩ := rationalExteriorFloorPasses_sound a upper hi k b S c.cubeRadius c.phaseBound hfloor
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hscale (n : Index) : sharpExteriorFourierWeight (a : ℝ) kr B (C*(hi : ℝ)) n =
      C * (w n : ℝ) := rationalSharpExteriorWeight_eq_physical a upper hi k b n
  obtain ⟨W,hW⟩ := exists_comparable_sharpExteriorWeight har kr B (C*(hi : ℝ)) S (by
    intro n hn
    rw [hscale]
    exact mul_pos hC (by exact_mod_cast hw n hn))
  have hw' (n : A.schurExteriorRows S F) : 0 < w n.1 := hw n.1 (Finset.mem_sdiff.mp n.2).2
  have hW' (n : A.schurExteriorRows S F) : W.weight n.1 = C*(w n.1 : ℝ) :=
    (hW n.1 (Finset.mem_sdiff.mp n.2).2).trans (hscale _)
  let z := rationalPhysicalComplexPhase q
  let pRight (E : ℝ) := massWeightedRightResidualOfRaw A.toTrig.field A.toTrig.boundedField E z
    S W (X.rawRight hFS)
  let pLeft (E : ℝ) := massWeightedLeftResidualOfRaw A.toTrig.field A.toTrig.boundedField E z
    S W (X.rawLeftAdjoint hFS)
  let pAdj (E : ℝ) := adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S) (pLeft E)
  let pEff (E : ℝ) := massWeightedTrialEffectiveOfRaw A.toTrig.field A.toTrig.boundedField E z
    S W (X.rawRight hFS) (X.rawLeftAdjoint hFS)
  let R (t : ℝ) := pRight (C*t)
  let L (t : ℝ) := pLeft (C*t)
  let La (t : ℝ) := pAdj (C*t)
  let Γ (t : ℝ) := pEff (C*t)
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  have hRa (t : ℝ) : R t = R 0 + (t : ℂ) • (R 1 - R 0) :=
    @scaled_operator_affine (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne pRight
      (massWeightedRightResidualOfRaw_affine A.toTrig.field A.toTrig.boundedField z S W (X.rawRight hFS)) C t
  have hLa (t : ℝ) : La t = La 0 + (t : ℂ) • (La 1 - La 0) :=
    @scaled_operator_affine (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne pAdj
      (massWeightedLeftResidualOfRaw_adjoint_affine A.toTrig.field A.toTrig.boundedField z S W
        (X.rawLeftAdjoint hFS)) C t
  have hΓa (t : ℝ) : Γ t = Γ 0 + (t : ℂ) • (Γ 1 - Γ 0) :=
    scaled_operator_affine pEff (massWeightedTrialEffectiveOfRaw_affine A.toTrig.field A.toTrig.boundedField z
      S W (X.rawRight hFS) (X.rawLeftAdjoint hFS)) C t
  have hLaNorm (t : ℝ) : ‖La t‖ = ‖L t‖ := LinearIsometryEquiv.norm_map _ _
  have hl₀ : ‖La (lo : ℝ)‖ ≤ Real.sqrt C * (c.leftLo.bound : ℝ) := by
    rw [hLaNorm]
    exact A.physicalLeftResidual_opNorm_le q lo X hFS W (fun n => w n.1) hw' hW' c.leftLo hLlo
  have hl₁ : ‖La (hi : ℝ)‖ ≤ Real.sqrt C * (c.leftHi.bound : ℝ) := by
    rw [hLaNorm]
    exact A.physicalLeftResidual_opNorm_le q hi X hFS W (fun n => w n.1) hw' hW' c.leftHi hLhi
  have hr₀ : ‖R (lo : ℝ)‖ ≤ Real.sqrt C * (c.rightLo.bound : ℝ) :=
    A.physicalRightResidual_opNorm_le q lo X hFS W (fun n => w n.1) hw' hW' c.rightLo hRlo
  have hr₁ : ‖R (hi : ℝ)‖ ≤ Real.sqrt C * (c.rightHi.bound : ℝ) :=
    A.physicalRightResidual_opNorm_le q hi X hFS W (fun n => w n.1) hw' hW' c.rightHi hRhi
  let mid : ℝ := ((lo : ℝ)+(hi : ℝ))/2
  let d : ℝ := ((hi : ℝ)-(lo : ℝ))/2
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hlohi)) (by norm_num)
  have hmidcast : (((lo+hi)/2 : ℚ) : ℝ) = mid := by unfold mid; norm_cast
  have hmid : ∀ v, (C*(c.midpoint.bound : ℝ))*‖v‖ ≤ ‖Γ mid v‖ := by
    rw [← hmidcast]
    exact A.physicalTrialSchur_lower_of_gram q ((lo+hi)/2) X hFS W c.midpoint hMid
  have hslope : ‖Γ 1-Γ 0‖ ≤ C*(c.slope.bound : ℝ) := by
    have hh := A.physicalTrialSchurSlope_opNorm_le q X hFS W c.slope hSlope
    simpa only [physicalTrialEffective,Rat.cast_one,Rat.cast_zero] using hh
  let LB := max (c.leftLo.bound : ℝ) (c.leftHi.bound : ℝ)
  let RB := max (c.rightLo.bound : ℝ) (c.rightHi.bound : ℝ)
  let err := C*(d*(c.slope.bound : ℝ))
  have hmargin : LB*RB < (c.midpoint.bound : ℝ)-d*(c.slope.bound : ℝ) := by
    dsimp only [LB,RB,d]
    exact_mod_cast hMargin
  intro E hE
  let t := E/C
  have ht : t ∈ Icc (lo : ℝ) (hi : ℝ) :=
    ⟨(le_div_iff₀ hC).mpr (by simpa only [mul_comm] using hE.1),
      (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hE.2)⟩
  have htE : C*t = E := by dsimp [t]; rw [mul_comm,div_mul_cancel₀ _ hC.ne']
  have hEnd : C*t ≤ C*(hi : ℝ) := by
    rw [htE]
    exact hE.2
  rw [← htE]
  obtain ⟨D, hD, hInv⟩ := weightedExteriorCompression_inverse_bound W A.toTrig.field A.toTrig.boundedField
    A.toTrig.field_symmetric hell kr bi (imaginaryPhaseQuadratic_le_of_upper _ bi hupper) hEnd S hW
  have hphase : phaseWithImaginaryPart kr bi = z := (rationalPhysicalComplexPhase_eq_split q).symm
  rw [hphase] at hD
  apply not_complexPresent_of_massWeightedResidual A.toTrig.field A.toTrig.boundedField _ z S W D hD hInv
    (weightedRightTrialOfRaw W S (X.rawRight hFS))
    (weightedLeftTrialOfRaw W S (X.rawLeftAdjoint hFS))
    (m := C*(c.midpoint.bound : ℝ)-err)
  change (∀ v, (C*(c.midpoint.bound : ℝ)-err)*‖v‖ ≤ ‖Γ t v‖) ∧
    ‖L t‖*‖R t‖ < C*(c.midpoint.bound : ℝ)-err
  have hErr : ‖Γ t-Γ mid‖ ≤ err := by
    calc
      _ ≤ d*‖Γ 1-Γ 0‖ := norm_at_energy_sub_midpoint Γ (Γ 1-Γ 0) hΓa ht
      _ ≤ d*(C*(c.slope.bound : ℝ)) := mul_le_mul_of_nonneg_left hslope hd
      _ = err := by dsimp [err]; ring
  refine ⟨lower_bound_of_operator_error (Γ mid) (Γ t) hmid hErr,?_⟩
  have hroot : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
  have hLeft : ‖L t‖ ≤ Real.sqrt C*LB := calc
    _ = ‖La t‖ := (hLaNorm t).symm
    _ ≤ max ‖La (lo : ℝ)‖ ‖La (hi : ℝ)‖ :=
      @interval_opNorm_le_endpoints (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne La hLa _ _ _ ht
    _ ≤ _ := max_le (hl₀.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hroot))
      (hl₁.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hroot))
  have hRight : ‖R t‖ ≤ Real.sqrt C*RB := calc
    _ ≤ max ‖R (lo : ℝ)‖ ‖R (hi : ℝ)‖ :=
      @interval_opNorm_le_endpoints (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne R hRa _ _ _ ht
    _ ≤ _ := max_le (hr₀.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hroot))
      (hr₁.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hroot))
  have hLeftNonneg := @interval_opNorm_nonneg (exteriorGraph 0 S) (EuclideanSpace ℂ S) _ ne _ _ (L t)
  have hRightNonneg := @interval_opNorm_nonneg (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne (R t)
  calc
    _ ≤ (Real.sqrt C*LB)*(Real.sqrt C*RB) :=
      mul_le_mul hLeft hRight hRightNonneg (hLeftNonneg.trans hLeft)
    _ = (Real.sqrt C)^2*(LB*RB) := by ring
    _ = C*(LB*RB) := by rw [Real.sq_sqrt hC.le]
    _ < C*(c.midpoint.bound : ℝ)-err := by
      simpa only [mul_sub,err] using mul_lt_mul_of_pos_left hmargin hC

/-- A passing interval certificate excludes flat bands throughout the
closed interval, including both endpoints. -/
theorem noFlatOn_of_schurIntervalWitness
    (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (a upper lo hi : ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurIntervalWitness S)
    (hFS : Disjoint F S) (hlohi : lo ≤ hi)
    (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i*v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    (hfloor : rationalExteriorFloorPasses a upper hi (fun j => (q j).re) (fun j => (q j).im)
      S c.cubeRadius c.phaseBound = true)
    (hEndpoints :
      let W (n : A.schurExteriorRows S F) :=
        (rationalSharpExteriorWeight a upper hi (fun j => (q j).re) (fun j => (q j).im) n.1)⁻¹
      c.leftLo.passesUpper (A.leftSchurResidual q lo X (A.schurExteriorRows S F))ᴴ (fun _ => 1) W = true ∧
      c.leftHi.passesUpper (A.leftSchurResidual q hi X (A.schurExteriorRows S F))ᴴ (fun _ => 1) W = true ∧
      c.rightLo.passesUpper (A.rightSchurResidual q lo X (A.schurExteriorRows S F)) (fun _ => 1) W = true ∧
      c.rightHi.passesUpper (A.rightSchurResidual q hi X (A.schurExteriorRows S F)) (fun _ => 1) W = true)
    (hMid : c.midpoint.passesLower (A.trialSchurMatrix q ((lo+hi)/2) X) (fun _ => 1) (fun _ => 1) = true)
    (hSlope : c.slope.passesUpper (A.trialSchurSlope q X) (fun _ => 1) (fun _ => 1) = true)
    (hMargin : max c.leftLo.bound c.leftHi.bound * max c.rightLo.bound c.rightHi.bound <
      c.midpoint.bound - ((hi-lo)/2)*c.slope.bound) :
    NoFlatOn A.toTrig.field (Icc (fourierEnergyUnit*(lo : ℝ)) (fourierEnergyUnit*(hi : ℝ))) := by
  have ha := (rationalExteriorFloorPasses_sound a upper hi _ _ S c.cubeRadius c.phaseBound hfloor).1
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  apply (noFlatOn_iff_not_flat A.toTrig.field _).mpr
  intro E hE hflat
  exact A.not_complexPresent_on_of_schurIntervalWitness q a upper lo hi X c hFS hlohi hell hupper
    hfloor hEndpoints hMid hSlope hMargin E hE
    ((flat_iff_complex_persistence A.toTrig.field A.toTrig.boundedField _ ha' hell E).mp hflat _)

end PeriodicAcoustic.RationalTrigTensor
