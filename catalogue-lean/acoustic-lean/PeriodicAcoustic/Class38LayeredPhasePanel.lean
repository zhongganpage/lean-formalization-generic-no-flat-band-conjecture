import PeriodicAcoustic.Class37CentralPanelGap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A simultaneous layered phase panel. Finite shifted π-lattice strips
can be removed while keeping a uniform zero-label transverse gap. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ENNReal Matrix

namespace PeriodicAcoustic.Class38

open Class35 Class37 Class43

/-- Bad first phases within ξ of the π-lattice, without a restriction
on the second phase. -/
def layeredPhaseStrip (ξ : ℝ) : Set TransversePhase :=
  {b | ∃ m : ℤ, |b 0-Real.pi*(m : ℝ)| < ξ}

theorem layeredPhaseStrip_measurable (ξ : ℝ) : MeasurableSet (layeredPhaseStrip ξ) := by
  have h : layeredPhaseStrip ξ = ⋃ m : ℤ, {b | |b 0-Real.pi*(m : ℝ)| < ξ} := by
    ext b
    simp [layeredPhaseStrip]
  rw [h]
  exact MeasurableSet.iUnion fun m =>
    (isOpen_lt (((continuous_apply 0).sub continuous_const).abs) continuous_const).measurableSet

theorem layeredPhaseStrip_reciprocal_periodic (ξ : ℝ) (b : TransversePhase) (n : TransverseIndex)
    (hb : b ∈ layeredPhaseStrip ξ) :
    b+transverseLatticeShift (2*Real.pi) n ∈ layeredPhaseStrip ξ := by
  obtain ⟨m,hm⟩ := hb
  refine ⟨m+2*n 0,?_⟩
  have h : (b+transverseLatticeShift (2*Real.pi) n) 0-Real.pi*((m+2*n 0 : ℤ) : ℝ) =
      b 0-Real.pi*(m : ℝ) := by
    simp only [transverseLatticeShift,Pi.add_apply,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    ring
  rw [h]
  exact hm

private theorem mem_three_intervals_of_layeredPhaseStrip {ξ x : ℝ}
    (hξ : ξ ≤ Real.pi/4) (hx : x ∈ Ioc 0 (2*Real.pi))
    (h : ∃ m : ℤ, |x-Real.pi*(m : ℝ)| < ξ) :
    x ∈ (Ioc 0 ξ ∪ Ioo (Real.pi-ξ) (Real.pi+ξ)) ∪ Ioc (2*Real.pi-ξ) (2*Real.pi) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hm
  have hm₀ : (0 : ℤ) ≤ m := by
    by_contra! hneg
    have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have hmπ := mul_le_mul_of_nonneg_left hm' Real.pi_pos.le
    linarith only [hx.1,hξ,hhi,hmπ,Real.pi_pos]
  have hm₂ : m ≤ 2 := by
    by_contra! hlarge
    have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
    have hmπ := mul_le_mul_of_nonneg_left hm' Real.pi_pos.le
    linarith only [hx.2,hξ,hlo,hmπ,Real.pi_pos]
  interval_cases m <;> norm_num at hlo hhi
  · exact Or.inl (Or.inl ⟨hx.1,by linarith only [hhi]⟩)
  · exact Or.inl (Or.inr ⟨by linarith only [hlo],by linarith only [hhi]⟩)
  · exact Or.inr ⟨by linarith only [hlo],hx.2⟩

/-- In one full transverse phase square, the π-periodic strip has
volume at most 4ξ times the length of the other phase period. -/
theorem volume_layeredPhaseStrip_le {ξ : ℝ} (hξ₀ : 0 ≤ ξ) (hξ : ξ ≤ Real.pi/4) :
    volume (transversePhaseBox (2*Real.pi) ∩ layeredPhaseStrip ξ) ≤
      ENNReal.ofReal (4*ξ*(2*Real.pi)) := by
  let p := 2*Real.pi
  let C₀ := Ioc 0 ξ
  let C₁ := Ioo (Real.pi-ξ) (Real.pi+ξ)
  let C₂ := Ioc (p-ξ) p
  let C := (C₀ ∪ C₁) ∪ C₂
  let T : TransversePhase ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have hT : MeasurePreserving T volume volume := volume_preserving_finTwoArrow ℝ
  have hC₀ : volume C₀ = ENNReal.ofReal ξ := by simp [C₀,Real.volume_Ioc]
  have hC₁ : volume C₁ = ENNReal.ofReal (2*ξ) := by
    change volume (Ioo (Real.pi-ξ) (Real.pi+ξ)) = _
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hC₂ : volume C₂ = ENNReal.ofReal ξ := by
    change volume (Ioc (p-ξ) p) = _
    rw [Real.volume_Ioc]
    congr 1
    ring
  have hC : volume C ≤ ENNReal.ofReal (4*ξ) := by
    refine (measure_union_le (C₀ ∪ C₁) C₂).trans ((add_le_add (measure_union_le C₀ C₁) le_rfl).trans_eq ?_)
    rw [hC₀,hC₁,hC₂,← ENNReal.ofReal_add hξ₀ (by positivity),
      ← ENNReal.ofReal_add (by positivity) hξ₀]
    congr 1
    ring
  have hsub : transversePhaseBox p ∩ layeredPhaseStrip ξ ⊆ T ⁻¹' (C ×ˢ Ioc 0 p) := by
    rintro b ⟨hb,hB⟩
    exact ⟨mem_three_intervals_of_layeredPhaseStrip hξ (hb 0) hB,hb 1⟩
  refine (measure_mono hsub).trans ?_
  rw [hT.measure_preimage ((((measurableSet_Ioc.union measurableSet_Ioo).union measurableSet_Ioc).prod
    measurableSet_Ioc : MeasurableSet (C ×ˢ Ioc 0 p)).nullMeasurableSet)]
  change (volume.prod volume) (C ×ˢ Ioc 0 p) ≤ _
  rw [Measure.prod_prod,Real.volume_Ioc,sub_zero,ENNReal.ofReal_mul (by positivity : 0 ≤ 4*ξ)]
  exact mul_le_mul_of_nonneg_right hC bot_le

/-- The shifted strip has the same upper volume bound on the physical
phase square, uniformly in the shift. -/
theorem volume_layeredShiftedPhaseStrip_le {ξ : ℝ} (hξ₀ : 0 ≤ ξ) (hξ : ξ ≤ Real.pi/4) (s : ℝ) :
    volume (transversePhaseBox (2*Real.pi) ∩
      (fun b : TransversePhase => b+![s,0]) ⁻¹' layeredPhaseStrip ξ) ≤
      ENNReal.ofReal (4*ξ*(2*Real.pi)) :=
  (volume_translated_periodic_set_le (by positivity : 0 < 2*Real.pi) ![s,0] (layeredPhaseStrip ξ)
    ((transversePhaseBox_measurable _).inter (layeredPhaseStrip_measurable _))
    (layeredPhaseStrip_reciprocal_periodic ξ)).trans (volume_layeredPhaseStrip_le hξ₀ hξ)

/-- Simultaneous avoidance of finite shifted π-strips and the closed
zero-label energy window. With a single strip ξ may equal π/4. -/
theorem exists_layeredTransverse_phasePanel_of_budget
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hthin : UniformTransverseThinBand G) :
    ∃ g > 0, ∀ {ι : Type*} [Fintype ι] (E : ℝ) (c : TransversePhase) (s : ι → ℝ) {ξ : ℝ},
      0 ≤ ξ → ξ ≤ Real.pi/4 →
      (Fintype.card ι : ℝ)*(4*ξ*(2*Real.pi)) ≤ (2*Real.pi)^2/2 →
      ∃ b ∈ transversePhaseBox (2*Real.pi),
        CentralReferenceWeakGap G hG 0 b c E g ∧
        ∀ i (m : ℤ), ξ ≤ |b 0+s i+Real.pi*(m : ℝ)| := by
  classical
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp [p]; positivity
  obtain ⟨δ,hδ,hsmall⟩ := hthin (ENNReal.ofReal (p^2/4)) (by positivity)
  let g := δ/2
  have hg : 0 < g := by dsimp [g]; positivity
  refine ⟨g,hg,?_⟩
  intro ι _ E c s ξ hξ₀ hξ hcard
  let B₀ := transversePhaseBox p ∩ transverseWeakBadSet G E g
  let U (i : ι) := transversePhaseBox p ∩
    (fun b : TransversePhase => b+![s i,0]) ⁻¹' layeredPhaseStrip ξ
  let B := B₀ ∪ ⋃ i, U i
  have hB₀ : volume B₀ < ENNReal.ofReal (p^2/4) := by
    refine (measure_mono (t := {b ∈ transversePhaseBox p |
      ∃ F : ℝ, |F-E| < δ ∧ TransverseWeakPresent G b F}) ?_).trans_lt (hsmall E)
    rintro b ⟨hb,F,hF,hpres⟩
    refine ⟨hb,F,abs_lt.mpr ⟨?_,?_⟩,hpres⟩
    · dsimp only [g] at hF
      linarith only [hF.1,hδ]
    · dsimp only [g] at hF
      linarith only [hF.2,hδ]
  have hU (i : ι) : volume (U i) ≤ ENNReal.ofReal (4*ξ*p) :=
    volume_layeredShiftedPhaseStrip_le hξ₀ hξ (s i)
  have hB₁ : volume (⋃ i, U i) ≤ ENNReal.ofReal (p^2/2) := by
    refine ((measure_iUnion_fintype_le volume _).trans (Finset.sum_le_sum (fun _ _ => hU _))).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      show (Fintype.card ι : ℝ≥0∞) = ENNReal.ofReal (Fintype.card ι : ℝ) by simp,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hcard
  have hB : volume B < volume (transversePhaseBox p) := by
    rw [transversePhaseBox_volume hp.le]
    refine ((measure_union_le B₀ (⋃ i, U i)).trans
      (add_le_add hB₀.le hB₁)).trans_lt ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hp)).mpr (by nlinarith only [sq_pos_of_pos hp])
  obtain ⟨b,hb,hbetter⟩ := not_subset.mp fun h => hB.not_ge (measure_mono h)
  have hzero : CentralReferenceWeakGap G hG 0 b c E g := by
    refine centralReferenceWeakGap_of_transverse_omission G hG hGsym hGpos 0 b c E hg
      (transverseReferenceBounded G hG c) (fun r hr F hF hpres => ?_)
    obtain rfl : r = 0 := by
      have hh := Finset.mem_Icc.mp hr
      simpa using le_antisymm hh.2 hh.1
    have hpb : TransverseWeakPresent G b F := by
      simpa only [shiftedTransversePhase_eq_add_smul,Int.cast_zero,mul_zero,zero_smul,add_zero] using hpres
    exact hbetter (Or.inl ⟨hb,F,hF,hpb⟩)
  refine ⟨b,hb,hzero,fun i m => ?_⟩
  by_contra! h
  apply hbetter
  refine Or.inr (mem_iUnion.mpr ⟨i,hb,-m,?_⟩)
  change |b 0+s i-Real.pi*((-m : ℤ) : ℝ)| < ξ
  simpa only [Int.cast_neg,mul_neg,sub_neg_eq_add] using h

/-- A fixed positive clearance for an arbitrary finite family of
shifted π-lattice strips. -/
theorem exists_layeredTransverse_phasePanel
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hthin : UniformTransverseThinBand G) :
    ∃ g > 0, ∀ {ι : Type*} [Fintype ι] (E : ℝ) (c : TransversePhase) (s : ι → ℝ),
      ∃ b ∈ transversePhaseBox (2*Real.pi),
        CentralReferenceWeakGap G hG 0 b c E g ∧
        ∀ i (m : ℤ), Real.pi/(4*((Fintype.card ι : ℝ)+1)) ≤ |b 0+s i+Real.pi*(m : ℝ)| := by
  obtain ⟨g,hg,h⟩ := exists_layeredTransverse_phasePanel_of_budget G hG hGsym hGpos hthin
  refine ⟨g,hg,?_⟩
  intro ι _ E c s
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let ξ := Real.pi/(4*(n+1))
  have hξ₀ : 0 ≤ ξ := by dsimp [ξ]; positivity
  have hξ₁ : ξ ≤ Real.pi/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*(n+1))).mpr
    nlinarith [mul_nonneg Real.pi_pos.le hn]
  exact h E c s hξ₀ hξ₁ (by
    change n*(4*(Real.pi/(4*(n+1)))*(2*Real.pi)) ≤ (2*Real.pi)^2/2
    have he : n*(4*(Real.pi/(4*(n+1)))*(2*Real.pi)) = n*((2*Real.pi)^2/2)/(n+1) := by
      field_simp
    rw [he]
    exact (div_le_iff₀ (by positivity : 0 < n+1)).mpr (by nlinarith [sq_nonneg Real.pi]))

/-- Physical first momentum in a diagonal layered sector. -/
def layeredFirstMomentum (b c : ℝ) (r m : ℤ) : ℝ := b+2*Real.pi*((m : ℝ)+(r : ℝ)*c)

/-- Exact difference of squares for arbitrary axial edge r→r+j and
transverse hop m→m+q. -/
theorem layeredFirstMomentum_sq_sub (b c : ℝ) (r j m q : ℤ) :
    layeredFirstMomentum b c (r+j) (m+q)^2-layeredFirstMomentum b c r m^2 =
      4*Real.pi*((q : ℝ)+(j : ℝ)*c) *
        (b+Real.pi*(2*(r : ℝ)+(j : ℝ))*c+Real.pi*((2*m+q : ℤ) : ℝ)) := by
  simp only [layeredFirstMomentum,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring

/-- A first-phase strip clearance gives the separation used in the
exact layered shell sandwich. -/
theorem layeredFirstMomentum_sq_sub_abs_lower {b c ξ : ℝ}
    (r j m q : ℤ)
    (hclear : ∀ k : ℤ, ξ ≤ |b+Real.pi*(2*(r : ℝ)+(j : ℝ))*c+Real.pi*(k : ℝ)|) :
    4*Real.pi*|((q : ℝ)+(j : ℝ)*c)| * ξ ≤
      |layeredFirstMomentum b c (r+j) (m+q)^2-layeredFirstMomentum b c r m^2| := by
  rw [layeredFirstMomentum_sq_sub,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 4*Real.pi)]
  exact mul_le_mul_of_nonneg_left (hclear (2*m+q)) (by positivity)

/-- Source layered bridge -1→+1. A single strip leaves the exact π/4
clearance and the zero-label weak gap, uniformly over all energies. -/
theorem exists_layeredTransverse_degreeTwo_phasePanel
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hthin : UniformTransverseThinBand G) :
    ∃ g > 0, ∀ (E c₁ : ℝ), ∃ b ∈ transversePhaseBox (2*Real.pi),
      CentralReferenceWeakGap G hG 0 b ![c₁,0] E g ∧
      (∀ k : ℤ, Real.pi/4 ≤ |b 0+Real.pi*(k : ℝ)|) ∧
      ∀ m q : ℤ, Real.pi^2*|((q : ℝ)+2*c₁)| ≤
        |layeredFirstMomentum (b 0) c₁ 1 (m+q)^2-layeredFirstMomentum (b 0) c₁ (-1) m^2| := by
  obtain ⟨g,hg,h⟩ := exists_layeredTransverse_phasePanel_of_budget G hG hGsym hGpos hthin
  refine ⟨g,hg,fun E c₁ => ?_⟩
  obtain ⟨b,hb,hgap,hclear⟩ := h E ![c₁,0] (fun _ : Unit => 0)
    (by positivity : 0 ≤ Real.pi/4) le_rfl (by norm_num; ring_nf; exact le_rfl)
  have hclear' (k : ℤ) : Real.pi/4 ≤ |b 0+Real.pi*(k : ℝ)| := by
    simpa only [add_zero] using hclear () k
  refine ⟨b,hb,hgap,hclear',fun m q => ?_⟩
  have hh := layeredFirstMomentum_sq_sub_abs_lower (b := b 0) (c := c₁) (ξ := Real.pi/4)
    (-1) 2 m q (fun k => by simpa using hclear' k)
  have he : 4*Real.pi*|((q : ℝ)+2*c₁)| * (Real.pi/4) = Real.pi^2*|((q : ℝ)+2*c₁)| := by ring
  rw [show ((2 : ℤ) : ℝ) = 2 by norm_num,show (-1 : ℤ)+2 = 1 by norm_num,he] at hh
  exact hh

end PeriodicAcoustic.Class38

