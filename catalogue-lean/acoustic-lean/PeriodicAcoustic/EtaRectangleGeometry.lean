import PeriodicAcoustic.EtaSchurRectangles
import PeriodicAcoustic.RationalOpenIntervalCover

/-! Geometry for finite parameter–energy rectangle panels. Inside a common
amplitude interval, coverage of the full energy window is a one-dimensional
rational computation. -/

open Set Filter
open scoped Topology

namespace PeriodicAcoustic.Inertia.R159
namespace EtaRationalRectangle

/-- Every rectangle in the panel must contain the target amplitude interval
in its amplitude interior. The union of their energy interiors must cover
the target closed energy window. -/
def windowCheck (boxes : List EtaRationalRectangle) (I J : ℚ × ℚ) : Bool :=
  decide (I.1 ≤ I.2) &&
    boxes.all (fun c => decide (c.amplitudeLo < I.1 ∧ I.2 < c.amplitudeHi)) &&
    RationalOpenIntervalCover.check (boxes.map fun c => (c.energyLo,c.energyHi)) J.1 J.2

theorem windowCheck_iff (boxes : List EtaRationalRectangle) (I J : ℚ × ℚ) :
    windowCheck boxes I J = true ↔
      I.1 ≤ I.2 ∧ J.1 ≤ J.2 ∧
      (∀ c ∈ boxes, c.amplitudeLo < I.1 ∧ I.2 < c.amplitudeHi) ∧
      ∀ e ∈ Icc (J.1 : ℝ) (J.2 : ℝ), ∃ c ∈ boxes, e ∈ c.energyInterior := by
  simp only [windowCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    RationalOpenIntervalCover.check_iff, List.mem_map]
  constructor
  · rintro ⟨⟨hI,hA⟩,hJ,hE⟩
    refine ⟨hI,hJ,hA,fun e he => ?_⟩
    obtain ⟨_,⟨c,hc,rfl⟩,hl,hr⟩ := hE e he
    exact ⟨c,hc,hl,hr⟩
  · rintro ⟨hI,hJ,hA,hE⟩
    refine ⟨⟨hI,hA⟩,hJ,fun e he => ?_⟩
    obtain ⟨c,hc,hl,hr⟩ := hE e he
    exact ⟨(c.energyLo,c.energyHi),⟨c,hc,rfl⟩,hl,hr⟩

theorem exists_mem_interior_of_windowCheck {boxes : List EtaRationalRectangle} {I J : ℚ × ℚ}
    (h : windowCheck boxes I J = true) {η e : ℝ}
    (hη : η ∈ Icc (I.1 : ℝ) (I.2 : ℝ)) (he : e ∈ Icc (J.1 : ℝ) (J.2 : ℝ)) :
    ∃ c ∈ boxes, (η,e) ∈ c.interior := by
  obtain ⟨_,_,hA,hE⟩ := (windowCheck_iff _ _ _).mp h
  obtain ⟨c,hc,he'⟩ := hE e he
  obtain ⟨hl,hr⟩ := hA c hc
  exact ⟨c,hc,⟨(show (c.amplitudeLo : ℝ) < I.1 by exact_mod_cast hl).trans_le hη.1,
    hη.2.trans_lt (show (I.2 : ℝ) < c.amplitudeHi by exact_mod_cast hr)⟩,he'⟩

/-- At a fixed real amplitude, a compact energy segment covered pointwise
by interiors admits a finite panel with a common, arbitrarily small
rational amplitude interval. The labels may carry additional proof data. -/
theorem exists_window_panel_of_pointwise {D : Type*} (box : D → EtaRationalRectangle)
    {η : ℝ} (a b : ℚ) (hη : η ∈ Ioo (a : ℝ) (b : ℝ)) (J : ℚ × ℚ) (hJ : J.1 ≤ J.2)
    (hcover : ∀ e ∈ Icc (J.1 : ℝ) (J.2 : ℝ), ∃ c : D, (η,e) ∈ (box c).interior) :
    ∃ (I : ℚ × ℚ) (T : List D), a ≤ I.1 ∧ I.2 ≤ b ∧ η ∈ Ioo (I.1 : ℝ) (I.2 : ℝ) ∧
      windowCheck (T.map box) I J = true := by
  classical
  have hU : Icc (J.1 : ℝ) (J.2 : ℝ) ⊆
      ⋃ c : {c : D // η ∈ (box c).amplitudeInterior}, (box c.val).energyInterior := by
    intro e he
    obtain ⟨c,hc⟩ := hcover e he
    exact mem_iUnion.mpr ⟨⟨c,hc.1⟩,hc.2⟩
  obtain ⟨T,hT⟩ := isCompact_Icc.elim_finite_subcover
    (fun c : {c : D // η ∈ (box c).amplitudeInterior} => (box c.val).energyInterior)
    (fun _ => isOpen_Ioo) hU
  let U := Ioo (a : ℝ) (b : ℝ) ∩ ⋂ c ∈ T, (box c.val).amplitudeInterior
  have hUo : IsOpen U := isOpen_Ioo.inter (isOpen_biInter_finset fun _ _ => isOpen_Ioo)
  have hηU : η ∈ U := ⟨hη, mem_iInter₂.mpr fun c _ => c.property⟩
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hUo.mem_nhds hηU)
  obtain ⟨s,hls,hsη⟩ := exists_rat_btwn hlr.1
  obtain ⟨t,hηt,htr⟩ := exists_rat_btwn hlr.2
  have hst : (s : ℝ) ≤ t := (hsη.trans hηt).le
  have hsU := hsub (show (s : ℝ) ∈ Ioo l r from ⟨hls,hsη.trans hlr.2⟩)
  have htU := hsub (show (t : ℝ) ∈ Ioo l r from ⟨hlr.1.trans hηt,htr⟩)
  let data := T.toList.map Subtype.val
  refine ⟨(s,t),data,by exact_mod_cast hsU.1.1.le,by exact_mod_cast htU.1.2.le,
    ⟨hsη,hηt⟩,(windowCheck_iff _ _ _).mpr ⟨by exact_mod_cast hst,hJ,?_,?_⟩⟩
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hd
    have hf' := Finset.mem_toList.mp hf
    exact ⟨by exact_mod_cast (mem_iInter₂.mp hsU.2 f hf').1,
      by exact_mod_cast (mem_iInter₂.mp htU.2 f hf').2⟩
  · intro e he
    obtain ⟨c,hc,he'⟩ := mem_iUnion₂.mp (hT he)
    exact ⟨box c.val,List.mem_map.mpr ⟨c.val,List.mem_map.mpr
      ⟨c,Finset.mem_toList.mpr hc,rfl⟩,rfl⟩,he'⟩

end EtaRationalRectangle
end PeriodicAcoustic.Inertia.R159
