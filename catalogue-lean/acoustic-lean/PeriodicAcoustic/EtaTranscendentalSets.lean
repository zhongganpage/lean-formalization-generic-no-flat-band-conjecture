import PeriodicAcoustic.EtaEffectiveExceptionalAvoidance
import PeriodicAcoustic.EtaSchurRectangles
import PeriodicAcoustic.EtaSeparatedAnchor
import PeriodicAcoustic.RationalPolynomialAvoidance
import Mathlib.Algebra.Polynomial.Roots

/-! The classical closed positive-measure part of Class 116 for the
literal tensor. The anchor is exactly the one used in Class 102. -/

open Set Filter MeasureTheory Polynomial
open scoped Topology ENNReal

namespace PeriodicAcoustic.Inertia.R159

/-- The stage tests the normalized window `[0,n+1]` and all integer
polynomials whose codes have appeared by that stage. -/
def etaStageGood (n : ℕ) : Set ℝ :=
  {η | |η| < 1 ∧
    (∀ e ∈ Icc (0 : ℝ) ((n : ℝ)+1), ¬ Flat (etaField η) (fourierEnergyUnit*e)) ∧
    ∀ p ∈ RationalPolynomialAvoidance.tests n, aeval η p ≠ 0}

theorem isOpen_etaStageGood (n : ℕ) : IsOpen (etaStageGood n) := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro η hη
  obtain ⟨hη₁,hgood,hroot⟩ := hη
  let K : Set ℝ := Icc 0 ((n : ℝ)+1)
  obtain ⟨l,r,hηlr,_,T,hT⟩ :=
    etaField_exists_closed_amplitude_panel (U := univ) univ_mem hη₁
      (K := K) isCompact_Icc hgood
  let U := ⋂ p ∈ (RationalPolynomialAvoidance.tests n).toFinset,
    {x : ℝ | aeval x p ≠ 0}
  have hU : IsOpen U := isOpen_biInter_finset fun p _ =>
    isOpen_ne_fun p.continuous_aeval continuous_const
  have hηU : η ∈ U := mem_iInter₂.mpr fun p hp => hroot p (List.mem_toFinset.mp hp)
  have hU' := (isOpen_Ioo.inter hU).mem_nhds
    (show η ∈ Ioo (l : ℝ) (r : ℝ) ∩ U from ⟨hηlr,hηU⟩)
  filter_upwards [hU'] with y hy
  have hyPair (e : ℝ) (he : e ∈ K) : |y| < 1 ∧ ¬ Flat (etaField y) (fourierEnergyUnit*e) := by
    have hyMem : (y,e) ∈ Icc (l : ℝ) (r : ℝ) ×ˢ K := ⟨Ioo_subset_Icc_self hy.1,he⟩
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hT hyMem)
    obtain ⟨_,hc⟩ := mem_iUnion.mp hc
    exact (etaField_nonflat_iff_exists_rectangle y e).mpr ⟨c.val,c.property,hc⟩
  have h0 : (0 : ℝ) ∈ K := ⟨le_rfl,by positivity⟩
  exact ⟨(hyPair 0 h0).1,fun e he => (hyPair e he).2,
    fun p hp => mem_iInter₂.mp hy.2 p (List.mem_toFinset.mpr hp)⟩

theorem finite_sdiff_etaStageGood_of_class49_anchor (hanchor : NoFlatOn Class49.tensor.field univ)
    {l r : ℝ} (hl : -1 < l) (hr : r < 1) (n : ℕ) :
    (Icc l r \ etaStageGood n).Finite := by
  classical
  let J := Icc l r
  have hJ (η : ℝ) (hη : η ∈ J) : |η| < 1 :=
    abs_lt.mpr ⟨hl.trans_le hη.1,hη.2.trans_lt hr⟩
  let H := fourierEnergyUnit*((n : ℝ)+1)
  let P := (RationalPolynomialAvoidance.tests n).toFinset
  let Z := ⋃ p ∈ P, p.rootSet ℝ
  have hZ : Z.Finite := P.finite_toSet.biUnion fun p _ => p.rootSet_finite ℝ
  have hbad := (etaField_generic_of_class49_noFlat hanchor).2 l r H (fun η hη => hJ η hη)
  apply (hbad.union hZ).subset
  rintro η ⟨hη,hmiss⟩
  by_cases hwin : NoFlatOn (etaField η) (Iic H)
  · right
    by_contra hz
    apply hmiss
    refine ⟨hJ η hη,fun e he => ?_,fun p hp hp' => ?_⟩
    · exact (noFlatOn_iff_not_flat _ _).mp hwin _ <|
        mul_le_mul_of_nonneg_left he.2 fourierEnergyUnit_pos.le
    · apply hz
      exact mem_iUnion₂.mpr ⟨p,List.mem_toFinset.mpr hp,
        (mem_rootSet_of_ne (RationalPolynomialAvoidance.ne_zero_of_mem_tests hp)).mpr hp'⟩
  · exact Or.inl ⟨hη,hwin⟩

theorem transcendental_and_noFlat_of_mem_all_etaStageGood {η : ℝ}
    (hη : ∀ n, η ∈ etaStageGood n) : Transcendental ℤ η ∧ NoFlatOn (etaField η) univ := by
  constructor
  · apply transcendental_iff.mpr
    intro p hroot
    by_contra hp
    obtain ⟨n,hn⟩ := RationalPolynomialAvoidance.exists_mem_tests_of_ne_zero hp
    exact (hη n).2.2 p hn hroot
  · apply (noFlatOn_iff_not_flat _ _).mpr
    intro E _ hflat
    have hfloor : 0 < min (1/50 : ℝ) (1-|η|) := lt_min (by norm_num) (sub_pos.mpr (hη 0).1)
    have hE₀ := present_nonneg hfloor.le (etaField_bounded η) (etaField_elliptic η) (hflat 0)
    let e := E/fourierEnergyUnit
    have he₀ : 0 ≤ e := div_nonneg hE₀ fourierEnergyUnit_pos.le
    obtain ⟨n,hen⟩ := exists_nat_ge e
    have hE : fourierEnergyUnit*e = E := by
      dsimp [e]
      rw [mul_comm,div_mul_cancel₀ _ fourierEnergyUnit_pos.ne']
    exact (hη n).2.1 e ⟨he₀,hen.trans (le_add_of_nonneg_right zero_le_one)⟩ (hE.symm ▸ hflat)

/-- Conditional on the Class 49 all-energy anchor, every nondegenerate
rational closed interval inside `(-1,1)` contains a nested closed set of
transcendental amplitudes which are good at every energy. The compound
loss in the specified Class 116 schedule leaves at least three quarters
of the starting measure. -/
theorem exists_eta_transcendental_noFlat_closed_of_class49_anchor
    (hanchor : NoFlatOn Class49.tensor.field univ)
    {l r : ℚ} (hl : -1 < l) (hlr : l < r) (hr : r < 1) :
    ∃ F : ℕ → Finset (ℚ × ℚ), F 0 = {(l,r)} ∧
      (∀ n, rationalClosedUnion (F (n+1)) ⊆ interior (rationalClosedUnion (F n))) ∧
      IsClosed (⋂ n, rationalClosedUnion (F n)) ∧
      (∀ η ∈ (⋂ n, rationalClosedUnion (F n)), η ∈ Icc (l : ℝ) (r : ℝ) ∧
        Transcendental ℤ η ∧ NoFlatOn (etaField η) univ) ∧
      ENNReal.ofReal (3/4) * volume (Icc (l : ℝ) (r : ℝ)) ≤ volume (⋂ n, rationalClosedUnion (F n)) ∧
      0 < volume (⋂ n, rationalClosedUnion (F n)) := by
  have hJ : rationalClosedUnion {(l,r)} = Icc (l : ℝ) (r : ℝ) := by simp [rationalClosedUnion]
  have hJ₀ : 0 < volume (rationalClosedUnion {(l,r)}) := by
    rw [hJ, Real.volume_Icc, ENNReal.ofReal_pos, sub_pos]
    exact_mod_cast hlr
  have hfull (n : ℕ) : volume (rationalClosedUnion {(l,r)} \ etaStageGood n) = 0 := by
    rw [hJ]
    exact (finite_sdiff_etaStageGood_of_class49_anchor hanchor (by exact_mod_cast hl)
      (by exact_mod_cast hr) n).countable.measure_zero volume
  obtain ⟨F,hF,hs,hclosed,hsub,hmeasure,hpos⟩ := exists_nested_rationalClosedUnion_avoiding_null_tests
    _ hJ₀ etaStageGood isOpen_etaStageGood hfull etaRetainedFraction etaRetainedFraction_lt_one
    (by norm_num : 0 < ENNReal.ofReal (3/4)) etaRetainedFraction_partial_product
  refine ⟨F,hF,?_,hclosed,?_,hJ ▸ hmeasure,hpos⟩
  · intro n η hη
    obtain ⟨p,hp,hηp⟩ := mem_iUnion₂.mp hη
    exact (((hs n).1 p hp).2 hηp).1
  · intro η hη
    obtain ⟨hηJ,hηn⟩ := hsub hη
    exact ⟨hJ ▸ hηJ,transcendental_and_noFlat_of_mem_all_etaStageGood (mem_iInter.mp hηn)⟩

/-- Every nonempty open subset of the admissible amplitude range contains
a closed positive-measure set of transcendental all-energy amplitudes,
conditional on the Class 49 anchor. -/
theorem exists_eta_transcendental_noFlat_closed_in_open_of_class49_anchor
    (hanchor : NoFlatOn Class49.tensor.field univ) {U : Set ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) (hsub : U ⊆ Ioo (-1) 1) :
    ∃ K ⊆ U, IsClosed K ∧ 0 < volume K ∧
      ∀ η ∈ K, Transcendental ℤ η ∧ NoFlatOn (etaField η) univ := by
  obtain ⟨η,hη⟩ := hne
  obtain ⟨a,b,hη',hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hη)
  obtain ⟨l,hal,hlη⟩ := exists_rat_btwn hη'.1
  obtain ⟨r,hηr,hrb⟩ := exists_rat_btwn hη'.2
  have hlr : l < r := by exact_mod_cast hlη.trans hηr
  have hJ : Icc (l : ℝ) (r : ℝ) ⊆ U :=
    fun _ hx => hab ⟨hal.trans_le hx.1,hx.2.trans_lt hrb⟩
  have hL := hsub (hJ (left_mem_Icc.mpr (hlη.trans hηr).le))
  have hR := hsub (hJ (right_mem_Icc.mpr (hlη.trans hηr).le))
  have hl : -1 < l := by exact_mod_cast hL.1
  have hr : r < 1 := by exact_mod_cast hR.2
  obtain ⟨F,_,_,hF,hall,_,hp⟩ := exists_eta_transcendental_noFlat_closed_of_class49_anchor
    hanchor hl hlr hr
  refine ⟨⋂ n, rationalClosedUnion (F n), fun x hx => hJ (hall x hx).1, hF,hp,?_⟩
  exact fun x hx => (hall x hx).2

end PeriodicAcoustic.Inertia.R159
