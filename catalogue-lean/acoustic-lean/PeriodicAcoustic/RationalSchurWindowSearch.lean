import PeriodicAcoustic.FirstPassingCode
import PeriodicAcoustic.RationalSchurSearch
import PeriodicAcoustic.RationalOpenIntervalCover

/-! Executable search for exact rational Schur certificate panels covering
an entire closed energy window at a fixed rational trigonometric tensor. -/

open Set

namespace PeriodicAcoustic.RationalTrigTensor.RawSchurInterval

/-- Validate all interval data and check open coverage of the target by
their interiors. Every check uses only the exact rational data. -/
def panelCheck (A : RationalTrigTensor) (a upper lo hi : ℚ) (panel : List RawSchurInterval) : Bool :=
  panel.all (fun c => c.check A a upper) &&
    RationalOpenIntervalCover.check (panel.map (fun c => (c.lo,c.hi))) lo hi

theorem noFlatOn_of_panelCheck {A : RationalTrigTensor} {a upper lo hi : ℚ}
    (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤
      (upper : ℝ) * (∑ i, v i ^ 2)) {panel : List RawSchurInterval}
    (hpanel : panelCheck A a upper lo hi panel = true) :
    NoFlatOn A.toTrig.field (Icc (fourierEnergyUnit*(lo : ℝ)) (fourierEnergyUnit*(hi : ℝ))) := by
  simp only [panelCheck, Bool.and_eq_true] at hpanel
  obtain ⟨hcheck,hcover⟩ := hpanel
  have hcover' := ((RationalOpenIntervalCover.check_iff _ _ _).mp hcover).2
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE
  let t := E / fourierEnergyUnit
  have ht : fourierEnergyUnit*t = E := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ fourierEnergyUnit_pos.ne'
  have htMem : t ∈ Icc (lo : ℝ) (hi : ℝ) := by
    exact ⟨le_of_mul_le_mul_left (by rw [ht]; exact hE.1) fourierEnergyUnit_pos,
      le_of_mul_le_mul_left (by rw [ht]; exact hE.2) fourierEnergyUnit_pos⟩
  obtain ⟨p,hp,hplt,htpr⟩ := hcover' t htMem
  obtain ⟨c,hcmem,rfl⟩ := List.mem_map.mp hp
  let hc := c.certify (List.all_eq_true.mp hcheck c hcmem)
  have hIoo : E ∈ Ioo (fourierEnergyUnit*(c.lo : ℝ)) (fourierEnergyUnit*(c.hi : ℝ)) := by
    rw [mem_Ioo, ← ht]
    exact ⟨mul_lt_mul_of_pos_left hplt fourierEnergyUnit_pos,
      mul_lt_mul_of_pos_left htpr fourierEnergyUnit_pos⟩
  have hc' : E ∈ hc.energyInterior := by
    simpa only [hc, certify, CertifiedSchurInterval.energyInterior] using hIoo
  exact (noFlatOn_iff_not_flat _ _).mp (hc.noFlatOn_energyInterval hell hupper) _ (Ioo_subset_Icc_self hc')

theorem exists_panelCheck_of_noFlatOn (A : RationalTrigTensor) {a upper lo hi : ℚ}
    (ha : 0 < a) (horder : lo ≤ hi) (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤
      (upper : ℝ) * (∑ i, v i ^ 2))
    (h : NoFlatOn A.toTrig.field (Icc (fourierEnergyUnit*(lo : ℝ)) (fourierEnergyUnit*(hi : ℝ)))) :
    ∃ panel : List RawSchurInterval, panelCheck A a upper lo hi panel = true := by
  classical
  obtain ⟨T,hT⟩ := (A.noFlatOn_compact_iff_finite_schurInterval_cover a upper ha hell hupper
    isCompact_Icc).mp h
  refine ⟨T.toList.map ofCertified,?_⟩
  simp only [panelCheck, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_,?_⟩
  · intro c hc
    obtain ⟨c',_,rfl⟩ := List.mem_map.mp hc
    exact check_ofCertified c'
  · apply (RationalOpenIntervalCover.check_iff _ _ _).mpr
    refine ⟨horder,fun t ht => ?_⟩
    have hE : fourierEnergyUnit*t ∈ Icc (fourierEnergyUnit*(lo : ℝ)) (fourierEnergyUnit*(hi : ℝ)) :=
      ⟨mul_le_mul_of_nonneg_left ht.1 fourierEnergyUnit_pos.le,
        mul_le_mul_of_nonneg_left ht.2 fourierEnergyUnit_pos.le⟩
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hT hE)
    obtain ⟨hcT,hc⟩ := mem_iUnion.mp hc
    refine ⟨(c.lo,c.hi),List.mem_map.mpr ⟨ofCertified c,
      List.mem_map.mpr ⟨c,Finset.mem_toList.mpr hcT,rfl⟩,rfl⟩,?_⟩
    exact ⟨lt_of_mul_lt_mul_left hc.1 fourierEnergyUnit_pos.le,
      lt_of_mul_lt_mul_left hc.2 fourierEnergyUnit_pos.le⟩

/-- Decode one proposed finite panel and retain it if it passes. -/
def checkPanelCode (A : RationalTrigTensor) (a upper lo hi : ℚ) (code : ℕ) :
    Option (List RawSchurInterval) :=
  (Encodable.decode code).filter (panelCheck A a upper lo hi)

theorem noFlatOn_iff_exists_passing_panelCode (A : RationalTrigTensor) {a upper lo hi : ℚ}
    (ha : 0 < a) (horder : lo ≤ hi) (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤
      (upper : ℝ) * (∑ i, v i ^ 2)) :
    NoFlatOn A.toTrig.field (Icc (fourierEnergyUnit*(lo : ℝ)) (fourierEnergyUnit*(hi : ℝ))) ↔
      ∃ code, (checkPanelCode A a upper lo hi code).isSome := by
  constructor
  · intro h
    obtain ⟨panel,hpanel⟩ := exists_panelCheck_of_noFlatOn A ha horder hell hupper h
    exact ⟨Encodable.encode panel,by simp [checkPanelCode, Encodable.encodek, hpanel]⟩
  · rintro ⟨code,hcode⟩
    exact noFlatOn_of_panelCheck hell hupper
      (Option.filter_eq_some_iff.mp (Option.eq_some_of_isSome hcode)).2

/-- Search through panel codes in increasing order. The no-flat-band
hypothesis proves termination and is erased during execution. -/
def searchWindowOfNoFlat (A : RationalTrigTensor) {a upper lo hi : ℚ}
    (ha : 0 < a) (horder : lo ≤ hi) (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤
      (upper : ℝ) * (∑ i, v i ^ 2))
    (h : NoFlatOn A.toTrig.field (Icc (fourierEnergyUnit*(lo : ℝ)) (fourierEnergyUnit*(hi : ℝ)))) :
    {panel : List RawSchurInterval // panelCheck A a upper lo hi panel = true} :=
  let existsCode := (noFlatOn_iff_exists_passing_panelCode A ha horder hell hupper).mp h
  let code := firstPassingCode (fun n => (checkPanelCode A a upper lo hi n).isSome) existsCode
  let found : (checkPanelCode A a upper lo hi code.val).isSome := code.property
  ⟨_,(Option.filter_eq_some_iff.mp (Option.eq_some_of_isSome found)).2⟩

end PeriodicAcoustic.RationalTrigTensor.RawSchurInterval

namespace PeriodicAcoustic.RationalSchurPointExample

/-- A one-certificate panel for the already verified cosine tensor. -/
def examplePanel : List RationalTrigTensor.RawSchurInterval :=
  [⟨zeroPhase,2/5,3/5,_,_,trial,intervalWitness⟩]

theorem panel_check_passes :
    RationalTrigTensor.RawSchurInterval.panelCheck tensor (4/5) (6/5) (9/20) (11/20) examplePanel = true := by
  have h : RationalOpenIntervalCover.check [(2/5,3/5)] (9/20) (11/20) = true := by decide +kernel
  simpa [RationalTrigTensor.RawSchurInterval.panelCheck, examplePanel,
    RationalTrigTensor.RawSchurInterval.check, interval_check_passes] using h

theorem panel_endpoint_check_fails :
    RationalTrigTensor.RawSchurInterval.panelCheck tensor (4/5) (6/5) (2/5) (3/5) examplePanel = false := by
  have h : RationalOpenIntervalCover.check [(2/5,3/5)] (2/5) (3/5) = false := by decide +kernel
  simpa [RationalTrigTensor.RawSchurInterval.panelCheck, examplePanel,
    RationalTrigTensor.RawSchurInterval.check, interval_check_passes] using h

end PeriodicAcoustic.RationalSchurPointExample
