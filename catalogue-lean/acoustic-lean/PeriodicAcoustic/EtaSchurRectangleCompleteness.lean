import PeriodicAcoustic.EtaPhysicalSchurRectangle
import PeriodicAcoustic.EtaRationalSchurRectangleData
import PeriodicAcoustic.EtaSchurLocalTrial
import PeriodicAcoustic.SchurMarginNeighborhood

/-! Completeness of the exact Fourier rectangle test, including at real
irrational amplitudes and energies. Choose the chart and trial first,
then shrink to rational corners without losing the strict margin. -/

noncomputable section

open Set Filter Matrix UnitAddTorus
open scoped Topology Matrix

namespace PeriodicAcoustic.Inertia.R159

attribute [local instance] circleHaarMeasureSpace

open RationalTrigTensor ComplexResidual

/-- A nonflat pair is strictly inside an accepted rational rectangle. -/
def EtaSchurRectangleData.LocallyComplete : Prop :=
  ∀ η e : ℝ, |η| < 1 → ¬ Flat (etaField η) (fourierEnergyUnit*e) →
    ∃ c : EtaSchurRectangleData, c.check = true ∧ (η,e) ∈ c.box.interior

private theorem exists_bracket_in_nhds {x : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    ∃ l r : ℚ, x ∈ Ioo (l : ℝ) (r : ℝ) ∧ Icc (l : ℝ) (r : ℝ) ⊆ U := by
  obtain ⟨a,b,hx,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨l,hal,hlx⟩ := exists_rat_btwn hx.1
  obtain ⟨r,hxr,hrb⟩ := exists_rat_btwn hx.2
  exact ⟨l,r,⟨hlx,hxr⟩,fun _ hy => hab ⟨hal.trans_le hy.1,hy.2.trans_lt hrb⟩⟩

section Rectangle

variable (box : EtaRationalRectangle)

private def boxCorner (i : Fin 4) : ℚ × ℚ :=
  ![(box.amplitudeLo,box.energyLo),(box.amplitudeLo,box.energyHi),
    (box.amplitudeHi,box.energyLo),(box.amplitudeHi,box.energyHi)] i

private def boxMidpoint : ℚ × ℚ :=
  ((box.amplitudeLo+box.amplitudeHi)/2,(box.energyLo+box.energyHi)/2)

private def coordinates (p : ℚ × ℚ) : ℝ × ℝ := (p.1,p.2)

private theorem corner_mem_rectangle (ha : box.amplitudeLo ≤ box.amplitudeHi)
    (he : box.energyLo ≤ box.energyHi) (i : Fin 4) : coordinates (boxCorner box i) ∈ box.rectangle := by
  have ha' : (box.amplitudeLo : ℝ) ≤ box.amplitudeHi := by exact_mod_cast ha
  have he' : (box.energyLo : ℝ) ≤ box.energyHi := by exact_mod_cast he
  have hal := left_mem_Icc.mpr ha'
  have har := right_mem_Icc.mpr ha'
  have hel := left_mem_Icc.mpr he'
  have her := right_mem_Icc.mpr he'
  fin_cases i
  · exact ⟨hal,hel⟩
  · exact ⟨hal,her⟩
  · exact ⟨har,hel⟩
  · exact ⟨har,her⟩

private theorem midpoint_mem_rectangle (ha : box.amplitudeLo ≤ box.amplitudeHi)
    (he : box.energyLo ≤ box.energyHi) : coordinates (boxMidpoint box) ∈ box.rectangle := by
  have ha' : (box.amplitudeLo : ℝ) ≤ box.amplitudeHi := by exact_mod_cast ha
  have he' : (box.energyLo : ℝ) ≤ box.energyHi := by exact_mod_cast he
  change ((box.amplitudeLo : ℝ) ≤ ((box.amplitudeLo+box.amplitudeHi)/2 : ℚ) ∧
    (((box.amplitudeLo+box.amplitudeHi)/2 : ℚ) : ℝ) ≤ box.amplitudeHi) ∧
    ((box.energyLo : ℝ) ≤ ((box.energyLo+box.energyHi)/2 : ℚ) ∧
      (((box.energyLo+box.energyHi)/2 : ℚ) : ℝ) ≤ box.energyHi)
  push_cast
  exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩

end Rectangle

set_option maxHeartbeats 3000000 in
private theorem exists_checked_rectangle_of_physical_bounds
    (box : EtaRationalRectangle) (a cap : ℚ) {S F : Finset Index}
    (X : SchurTrial S F) (hFS : Disjoint F S) (W : ComparableFourierWeight)
    (ha : 0 < a) (hfloor : a ≤ min (1/50) (1-max |box.amplitudeLo| |box.amplitudeHi|))
    (hA : box.amplitudeLo ≤ box.amplitudeHi) (hE : box.energyLo ≤ box.energyHi)
    (hcap : box.energyHi ≤ cap)
    (hW : ∀ n ∉ S, W.weight n =
      fourierEnergyUnit * (rationalSharpExteriorWeight a 0 cap box.phase (fun _ => 0) n : ℝ))
    (radius : ℕ) (phaseBound : ℚ)
    (hfloorPass : rationalExteriorFloorPasses a 0 cap box.phase (fun _ => 0) S radius phaseBound = true)
    (L R G D : ℚ) (hL : 0 ≤ L) (hR : 0 ≤ R) (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hm : L*R < G-D)
    (U : Set (ℝ × ℝ)) (hU : box.rectangle ⊆ U)
    (hNear :
      let z := phaseWithImaginaryPart (normalizedRationalRealPhase box.phase) 0
      (∀ p ∈ U,
        ‖etaPhysicalLeft z S W (X.rawLeftAdjoint hFS) p‖ ≤ Real.sqrt fourierEnergyUnit*(L : ℝ) ∧
        ‖etaPhysicalRight z S W (X.rawRight hFS) p‖ ≤ Real.sqrt fourierEnergyUnit*(R : ℝ) ∧
        ∀ v, (fourierEnergyUnit*(G : ℝ))*‖v‖ ≤ ‖etaPhysicalEffective z S W
          (X.rawRight hFS) (X.rawLeftAdjoint hFS) p v‖) ∧
      ∀ p ∈ U, ∀ t ∈ U, ‖etaPhysicalEffective z S W (X.rawRight hFS) (X.rawLeftAdjoint hFS) p -
        etaPhysicalEffective z S W (X.rawRight hFS) (X.rawLeftAdjoint hFS) t‖ ≤ fourierEnergyUnit*(D : ℝ)) :
    ∃ c : EtaSchurRectangleData, c.box = box ∧ c.check = true := by
  classical
  let q : Fin 3 → GaussianRat := fun j => QuadraticAlgebra.C (box.phase j)
  let z := phaseWithImaginaryPart (normalizedRationalRealPhase box.phase) 0
  let w (n : Index) := rationalSharpExteriorWeight a 0 cap box.phase (fun _ => 0) n
  let md := boxMidpoint box
  let Q (i : Fin 4) := boxCorner box i
  have hw (n : Index) (hn : n ∉ S) : 0 < w n :=
    (rationalExteriorFloorPasses_sound _ _ _ _ _ _ _ _ hfloorPass).2 n hn
  have hmd : coordinates md ∈ U := hU (midpoint_mem_rectangle box hA hE)
  have hQ (i : Fin 4) : coordinates (Q i) ∈ U := hU (corner_mem_rectangle box hA hE i)
  have hLeft (p : ℚ × ℚ) :
      (etaRationalTensor p.1).physicalLeftResidual q p.2 X hFS W =
        etaPhysicalLeft z S W (X.rawLeftAdjoint hFS) (coordinates p) := by
    rw [etaRational_physicalLeft_eq_literal, show rationalPhysicalComplexPhase q = z from
      EtaSchurLocalTrial.rational_real_phase_eq _]
    rfl
  have hRight (p : ℚ × ℚ) :
      (etaRationalTensor p.1).physicalRightResidual q p.2 X hFS W =
        etaPhysicalRight z S W (X.rawRight hFS) (coordinates p) := by
    rw [etaRational_physicalRight_eq_literal, show rationalPhysicalComplexPhase q = z from
      EtaSchurLocalTrial.rational_real_phase_eq _]
    rfl
  have hEffective (p : ℚ × ℚ) :
      (etaRationalTensor p.1).physicalTrialEffective q p.2 X hFS W =
        etaPhysicalEffective z S W (X.rawRight hFS) (X.rawLeftAdjoint hFS) (coordinates p) := by
    rw [etaRational_physicalEffective_eq_literal, show rationalPhysicalComplexPhase q = z from
      EtaSchurLocalTrial.rational_real_phase_eq _]
    rfl
  obtain ⟨gM,hMb,hMc⟩ := (etaRationalTensor md.1).exists_effectiveGram_of_lower_bound q md.2 X hFS W
    G hG (by rw [hEffective]; exact (hNear.1 _ hmd).2.2)
  have hex (i : Fin 4) :
      ∃ gL gR gD : GaussianGramWitness S,
        gL.bound = L ∧ gR.bound = R ∧ gD.bound = D ∧
        let p := Q i
        let A := etaRationalTensor p.1
        let C := A.schurExteriorRows S F
        gL.passesUpper (A.leftSchurResidual q p.2 X C)ᴴ (fun _ => 1) (fun n : C => (w n.1)⁻¹) = true ∧
        gR.passesUpper (A.rightSchurResidual q p.2 X C) (fun _ => 1) (fun n : C => (w n.1)⁻¹) = true ∧
        gD.passesUpper (A.trialSchurMatrix q p.2 X - (etaRationalTensor md.1).trialSchurMatrix q md.2 X)
          (fun _ => 1) (fun _ => 1) = true := by
    let p := Q i
    let A := etaRationalTensor p.1
    let C := A.schurExteriorRows S F
    have hw' (n : C) : 0 < w n.1 := hw n.1 (Finset.mem_sdiff.mp n.2).2
    have hW' (n : C) : W.weight n.1 = fourierEnergyUnit*(w n.1 : ℝ) :=
      hW n.1 (Finset.mem_sdiff.mp n.2).2
    obtain ⟨gL,hLb,hLc⟩ := A.exists_leftResidualGram_of_opNorm_le q p.2 X hFS W
      (fun n : C => w n.1) hw' hW' L hL (by rw [hLeft]; exact (hNear.1 _ (hQ i)).1)
    obtain ⟨gR,hRb,hRc⟩ := A.exists_rightResidualGram_of_opNorm_le q p.2 X hFS W
      (fun n : C => w n.1) hw' hW' R hR (by rw [hRight]; exact (hNear.1 _ (hQ i)).2.1)
    obtain ⟨gD,hDb,hDc⟩ := exists_effectiveDifferenceGram_of_opNorm_le A (etaRationalTensor md.1)
      q p.2 md.2 X hFS W D hD (by rw [hEffective p,hEffective md]; exact hNear.2 _ (hQ i) _ hmd)
    exact ⟨gL,gR,gD,hLb,hRb,hDb,hLc,hRc,hDc⟩
  choose gL gR gD hLb hRb hDb hLc hRc hDc using hex
  let c : EtaSchurRectangleData := ⟨box,a,cap,S,F,X,⟨radius,phaseBound,gL,gR,gM,gD⟩⟩
  refine ⟨c,rfl,(c.check_iff).mpr ⟨⟨hFS,hA,hE,hcap,ha,hfloor⟩,hfloorPass,hMc,?_,?_⟩⟩
  · exact fun i => ⟨hLc i,hRc i,hDc i⟩
  · change EtaSchurRectangleData.cornerMax (fun i => (gL i).bound) *
      EtaSchurRectangleData.cornerMax (fun i => (gR i).bound) <
      gM.bound-EtaSchurRectangleData.cornerMax (fun i => (gD i).bound)
    simpa only [hLb,hRb,hDb,hMb,EtaSchurRectangleData.cornerMax_const] using hm

set_option maxHeartbeats 3500000 in
/-- Every admissible nonflat pair lies in the interior of a rectangle
accepted by the finite Gaussian-rational checker. -/
theorem etaSchurRectangle_locallyComplete : EtaSchurRectangleData.LocallyComplete := by
  intro η e hη hO
  have hdom := abs_lt.mp hη
  obtain ⟨l,hl,hlη⟩ := exists_rat_btwn hdom.1
  obtain ⟨r,hηr,hr⟩ := exists_rat_btwn hdom.2
  have hl₁ : |l| < 1 := by exact_mod_cast abs_lt.mpr ⟨hl,hlη.trans hdom.2⟩
  have hr₁ : |r| < 1 := by exact_mod_cast abs_lt.mpr ⟨hdom.1.trans hηr,hr⟩
  let a := min (1/50 : ℚ) (1-max |l| |r|)
  have ha : 0 < a := lt_min (by norm_num) (sub_pos.mpr (max_lt hl₁ hr₁))
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hEll := EtaSchurLocalTrial.elliptic_of_endpoint_floor (a := a) (l := l) (r := r) le_rfl
    (show η ∈ Icc (l : ℝ) (r : ℝ) from ⟨hlη.le,hηr.le⟩)
  obtain ⟨q,hq⟩ := exists_rationalRealPhase_omission_of_not_flat (etaField η) (etaField_bounded η)
    har hEll _ hO
  obtain ⟨cap,hcap⟩ := exists_rat_gt e
  obtain ⟨S,F,W,hFS,X,m,hW,⟨radius,bound,hfloorPass⟩,_,hpass⟩ :=
    EtaSchurLocalTrial.exists_trial_of_real_omission q a cap ha hEll hcap.le hq
  let z := phaseWithImaginaryPart (normalizedRationalRealPhase q) 0
  let Lp (p : ℝ × ℝ) := ‖etaPhysicalLeft z S W (X.rawLeftAdjoint hFS) p‖
  let Rp (p : ℝ × ℝ) := ‖etaPhysicalRight z S W (X.rawRight hFS) p‖
  let Γ := etaPhysicalEffective z S W (X.rawRight hFS) (X.rawLeftAdjoint hFS)
  let extNorm := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  have hLp₀ : 0 ≤ Lp (η,e) :=
    @parameter_opNorm_nonnegative (exteriorGraph 0 S) (EuclideanSpace ℂ S) _ extNorm _ _
      (etaPhysicalLeft z S W (X.rawLeftAdjoint hFS) (η,e))
  have hRp₀ : 0 ≤ Rp (η,e) :=
    @parameter_opNorm_nonnegative (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ extNorm
      (etaPhysicalRight z S W (X.rawRight hFS) (η,e))
  have hm₀ : ∀ v, m*‖v‖ ≤ ‖Γ (η,e) v‖ := hpass.1
  have hm₁ : Lp (η,e)*Rp (η,e) < m := hpass.2
  obtain ⟨L,R,G,D,hL,hR,hG,hD,hm,U,hU,hupper,hdelta⟩ :=
    exists_normalized_schur_margin_neighborhood Lp Rp Γ (η,e) fourierEnergyUnit_pos
      hLp₀ hRp₀
      (continuous_etaPhysicalLeft_norm z S W (X.rawLeftAdjoint hFS))
      (continuous_etaPhysicalRight_norm z S W (X.rawRight hFS))
      (continuous_etaPhysicalEffective z S W (X.rawRight hFS) (X.rawLeftAdjoint hFS))
      hm₀ hm₁
  obtain ⟨Uη,hUη,Ue,hUe,hsub⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨loη,hiη,hη',hsubη⟩ := exists_bracket_in_nhds
    (inter_mem hUη (isOpen_Ioo.mem_nhds (show η ∈ Ioo (l : ℝ) (r : ℝ) from ⟨hlη,hηr⟩)))
  obtain ⟨loE,hiE,he',hsubE⟩ := exists_bracket_in_nhds (inter_mem hUe (Iio_mem_nhds hcap))
  have hA : loη ≤ hiη := by exact_mod_cast (hη'.1.trans hη'.2).le
  have hE : loE ≤ hiE := by exact_mod_cast (he'.1.trans he'.2).le
  have hA' : (loη : ℝ) ≤ hiη := (hη'.1.trans hη'.2).le
  have hE' : (loE : ℝ) ≤ hiE := (he'.1.trans he'.2).le
  have hcapR : (hiE : ℝ) < (cap : ℝ) := (hsubE (right_mem_Icc.mpr hE')).2
  have hcap' : hiE ≤ cap := by exact_mod_cast hcapR.le
  have hleft : l ≤ loη := by exact_mod_cast (hsubη (left_mem_Icc.mpr hA')).2.1.le
  have hright : hiη ≤ r := by exact_mod_cast (hsubη (right_mem_Icc.mpr hA')).2.2.le
  have habs (s : ℚ) (hs : s ∈ Icc l r) : |s| ≤ max |l| |r| := by
    have hs' : (s : ℝ) ∈ Icc (l : ℝ) (r : ℝ) := ⟨by exact_mod_cast hs.1,by exact_mod_cast hs.2⟩
    exact_mod_cast EtaSchurLocalTrial.abs_le_max_abs_of_mem_Icc hs'
  have hfloor : a ≤ min (1/50) (1-max |loη| |hiη|) :=
    min_le_min_left _ (sub_le_sub_left (max_le
      (habs loη ⟨hleft,hA.trans hright⟩) (habs hiη ⟨hleft.trans hA,hright⟩)) 1)
  let box : EtaRationalRectangle := ⟨loη,hiη,loE,hiE,q⟩
  have hbox : box.rectangle ⊆ U :=
    (prod_mono (fun _ hn => (hsubη hn).1) (fun _ hn => (hsubE hn).1)).trans hsub
  obtain ⟨c,hc,hcheck⟩ := exists_checked_rectangle_of_physical_bounds box a cap X hFS W
    ha hfloor hA hE hcap' hW radius bound hfloorPass L R G D hL.le hR.le hG.le hD.le hm U hbox ⟨hupper,hdelta⟩
  exact ⟨c,hcheck,hc.symm ▸ (show (η,e) ∈ box.interior from ⟨hη',he'⟩)⟩

end PeriodicAcoustic.Inertia.R159
