import PeriodicAcoustic.UniformApproximationAffineCover
import PeriodicAcoustic.SeparatedAnchor
import PeriodicAcoustic.AffineCollisionContinuation
import PeriodicAcoustic.ResolventIncrementGenericity

/-! Isolation of the exceptional parameters on general affine elliptic
paths, from the common-spectrum argument and a separated anchor. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic.UniformAffineCover

open Inertia.R159

private theorem affine_zero_field (A B : Field) : affineField A B 0 = A := by
  funext x i j
  simp [affineField]

private theorem uniform_floor_between (A B : Field) {l u a b : ℝ} (hlu : l < u)
    (hl : RealElliptic (affineField A B l) a) (hu : RealElliptic (affineField A B u) b)
    (t : ℝ) (ht : t ∈ Icc l u) : RealElliptic (affineField A B t) (min a b) := by
  let s := (t-l)/(u-l)
  have hden : 0 < u-l := sub_pos.mpr hlu
  have hs₀ : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) hden.le
  have hs₁ : s ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right ht.2 _)
  have ht' : (1-s)*l+s*u = t := by
    have h := div_mul_cancel₀ (t-l) hden.ne'
    change s*(u-l) = t-l at h
    nlinarith only [h]
  intro x v
  have hview (i j : Fin 3) :
      affineField A B t x i j = (1-s)*affineField A B l x i j+s*affineField A B u x i j := by
    conv_lhs => rw [← ht']
    unfold affineField
    ring
  have hv : 0 ≤ ∑ i, (v i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl' := (mul_le_mul_of_nonneg_right (min_le_left a b) hv).trans (hl x v)
  have hu' := (mul_le_mul_of_nonneg_right (min_le_right a b) hv).trans (hu x v)
  calc
    _ = (1-s)*(min a b * ∑ i, (v i)^2)+s*(min a b * ∑ i, (v i)^2) := by ring
    _ ≤ (1-s)*(∑ i, ∑ j, affineField A B l x i j*(v i*v j))+
          s*(∑ i, ∑ j, affineField A B u x i j*(v i*v j)) :=
      add_le_add (mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr hs₁))
        (mul_le_mul_of_nonneg_left hu' hs₀)
    _ = _ := by
      simp only [hview,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

/-- The full uniformly elliptic domain of an affine stiffness path is an
interval. Intermediate parameters inherit the smaller endpoint floor. -/
theorem incrementDomain_ordConnected (A C : Field) : (incrementEllipticityDomain A C).OrdConnected := by
  constructor
  intro l hl u hu s hs
  by_cases hlu : l < u
  · obtain ⟨a, ha, hla⟩ := hl
    obtain ⟨b, hb, hub⟩ := hu
    exact ⟨min a b, lt_min ha hb, uniform_floor_between A C hlu hla hub s hs⟩
  · have hsl : s = l := (hs.2.trans (le_of_not_gt hlu)).antisymm hs.1
    exact hsl.symm ▸ hl

/-- A uniformly elliptic base supplies the zero parameter of the interval. -/
theorem zero_mem_incrementDomain (A C : Field)
    (hbase : ∃ a > 0, RealElliptic A a) : (0 : ℝ) ∈ incrementEllipticityDomain A C := by
  change ∃ a > 0, RealElliptic (affineField A C 0) a
  rwa [affine_zero_field]

private theorem exists_bracket_about_segment {D : Set ℝ} (ho : IsOpen D) (hc : IsPreconnected D)
    {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (h0 : (0:ℝ) ∈ D) :
    ∃ l u : ℝ, l < min a 0 ∧ max b 0 < u ∧ Icc l u ⊆ D := by
  have hm : min a 0 ∈ D := by
    rcases le_total a 0 with h|h
    · simpa only [min_eq_left h] using ha
    · simpa only [min_eq_right h] using h0
  have hM : max b 0 ∈ D := by
    rcases le_total b 0 with h|h
    · simpa only [max_eq_right h] using h0
    · simpa only [max_eq_left h] using hb
  obtain ⟨l₀,l₁,hl,hleft⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hm)
  obtain ⟨u₀,u₁,hu,hright⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hM)
  let l := (l₀+min a 0)/2
  let u := (max b 0+u₁)/2
  have hlD : l ∈ D := hleft ⟨by dsimp [l]; linarith only [hl.1],by dsimp [l]; linarith only [hl.1,hl.2]⟩
  have huD : u ∈ D := hright ⟨by dsimp [u]; linarith only [hu.1,hu.2],by dsimp [u]; linarith only [hu.2]⟩
  exact ⟨l,u,by dsimp [l]; linarith only [hl.1],by dsimp [u]; linarith only [hu.2],
    hc.ordConnected.out hlD huD⟩

private theorem countable_collisions_about_zero (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) {D : Set ℝ} (ho : IsOpen D)
    (hsym : ∀ s x i j, affineField A B s x i j = affineField A B s x j i)
    (hadm : ∀ s ∈ D, ∃ a > 0, RealElliptic (affineField A B s) a)
    {l u γ : ℝ} (hl : l ≤ 0) (hu : 0 ≤ u) (hγ : 0 < γ)
    (hJ : Icc l u ⊆ D) (hell : ∀ s ∈ Icc l u, RealElliptic (affineField A B s) γ)
    (k₀ k₁ : Phase) (hsep : SeparatedFibres A k₀ k₁) :
    {t ∈ Icc l u | ∃ E, Present (affineField A B t) k₀ E ∧
      Present (affineField A B t) k₁ E}.Countable := by
  have hloc (s : ℝ) (hs : s ∈ Icc l u) :
      ∀ᶠ t in 𝓝 s, ∃ a > 0, RealElliptic (affineField A B t) a := by
    have hd : ∀ᶠ t in 𝓝 s, t ∈ D := ho.mem_nhds (hJ hs)
    exact hd.mono hadm
  have hCleft := affineCollisionParameters_countable_of_separated_endpoint A B hA hB
    l 0 k₀ k₁ hsym hγ
    (fun t ht => hell t ⟨ht.1,ht.2.trans hu⟩)
    (fun t ht => hloc t ⟨ht.1,ht.2.trans hu⟩)
    (by rwa [affine_zero_field])
  let B' : Field := fun x i j => -B x i j
  have hB' : BoundedField B' := by
    obtain ⟨b,hb⟩ := hB.bound
    exact ⟨fun i j => (hB.measurable i j).neg,
      ⟨b,fun i j => by simpa only [B',abs_neg] using hb i j⟩⟩
  have hrev (t : ℝ) : affineField A B' t = affineField A B (-t) := by
    funext x i j
    simp only [affineField,B',mul_neg,neg_mul]
  have himage (t : ℝ) (ht : t ∈ Icc (-u) 0) : -t ∈ Icc l u :=
    ⟨hl.trans (by linarith only [ht.2]), by linarith only [ht.1]⟩
  have hCright := affineCollisionParameters_countable_of_separated_endpoint A B' hA hB'
    (-u) 0 k₀ k₁ (fun t => by rw [hrev]; exact hsym (-t)) hγ
    (fun t ht => by rw [hrev]; exact hell (-t) (himage t ht))
    (fun t ht => by
      have h : ∀ᶠ s in 𝓝 t, ∃ a > 0, RealElliptic (affineField A B (-s)) a :=
        (continuous_neg.continuousAt (x := t)).tendsto.eventually (hloc (-t) (himage t ht))
      exact h.mono fun s hs => by rwa [hrev])
    (by rwa [affine_zero_field])
  apply (hCleft.union (hCright.image Neg.neg)).mono
  rintro t ⟨ht,E,h₀,h₁⟩
  by_cases ht₀ : t ≤ 0
  · exact Or.inl ⟨⟨ht.1,ht₀⟩,fun h => h E ⟨h₀,h₁⟩⟩
  · have ht' : -t ∈ Icc (-u) 0 := ⟨neg_le_neg ht.2,neg_nonpos.mpr (le_of_not_ge ht₀)⟩
    refine Or.inr ⟨-t,⟨ht',?_⟩,neg_neg _⟩
    rw [hrev,neg_neg]
    exact fun h => h E ⟨h₀,h₁⟩

/-- On every compact subinterval of the connected elliptic domain, only
finitely many parameters can have a flat energy in a prescribed bounded
nonnegative energy window. The no-flat anchor is the actual fibre at zero. -/
theorem affine_flatParameters_finite_on_window (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) {D : Set ℝ}
    (ho : IsOpen D) (hc : IsPreconnected D) (h0 : (0:ℝ) ∈ D)
    (hsym : ∀ s x i j, affineField A B s x i j = affineField A B s x j i)
    (hadm : ∀ s ∈ D, ∃ a > 0, RealElliptic (affineField A B s) a)
    (hanchor : NoFlatOn A univ) {l u E₀ E₁ : ℝ}
    (hlu : l ≤ u) (hD : Icc l u ⊆ D) (hE₀ : 0 ≤ E₀) :
    {t ∈ Icc l u | ∃ E ∈ Icc E₀ E₁, Flat (affineField A B t) E}.Finite := by
  obtain ⟨l',u',hl,hu,hJ⟩ := exists_bracket_about_segment ho hc
    (hD ⟨le_rfl,hlu⟩) (hD ⟨hlu,le_rfl⟩) h0
  have hl₀ : l' < 0 := hl.trans_le (min_le_right _ _)
  have hu₀ : 0 < u' := (le_max_right _ _).trans_lt hu
  have hlu' := hl₀.trans hu₀
  obtain ⟨a,ha,hleft⟩ := hadm l' (hJ ⟨le_rfl,hlu'.le⟩)
  obtain ⟨b,hb,hright⟩ := hadm u' (hJ ⟨hlu'.le,le_rfl⟩)
  have hell := uniform_floor_between A B hlu' hleft hright
  have hmin : 0 < min a b := lt_min ha hb
  have hEll0 := hell 0 ⟨hl₀.le,hu₀.le⟩
  rw [affine_zero_field] at hEll0
  obtain ⟨k,hk⟩ := exists_separatedFibres_in_open_of_noFlat A hA
    (by simpa only [affine_zero_field] using hsym 0) hmin hEll0 hanchor 0 univ isOpen_univ univ_nonempty
  let Q := Icc l u ×ˢ Icc E₀ E₁
  let J := Icc l' u'
  have hK : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hcount := countable_collisions_about_zero A B hA hB ho hsym hadm
    hl₀.le hu₀.le hmin hJ hell 0 k hk.2
  have hfin := affine_two_phase_collision_finite_on_compact A B hA hB 0 k hK
    (J := J) (fun p hp => Icc_mem_nhds
      ((hl.trans_le (min_le_left _ _)).trans_le hp.1.1)
      (hp.1.2.trans_lt ((le_max_left _ _).trans_lt hu)))
    (fun p hp => hE₀.trans hp.2.1) (fun t ht => hadm t (hJ ht)) (fun t _ => hsym t) hcount
  apply hfin.subset
  rintro t ⟨ht,E,hE,hFlat⟩
  exact ⟨(t,E),⟨⟨ht,hE⟩,hFlat 0,hFlat k⟩,rfl⟩

/-- Every flat parameter of the affine family is isolated in a rational
amplitude bracket after fixing a bounded rational energy window that
contains one of its flat energies. -/
theorem exists_isolatedWindowException_of_affine_anchor (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) {D : Set ℝ}
    (ho : IsOpen D) (hc : IsPreconnected D) (h0 : (0:ℝ) ∈ D)
    (hsym : ∀ s x i j, affineField A B s x i j = affineField A B s x j i)
    (hadm : ∀ s ∈ D, ∃ a > 0, RealElliptic (affineField A B s) a)
    (hanchor : NoFlatOn A univ) {s E : ℝ} (hs : s ∈ D) (hf : Flat (affineField A B s) E) :
    ∃ I K : ℚ × ℚ, IsolatedWindowException (affineField A B) D I K s := by
  obtain ⟨l,u,hlu,hD⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hs)
  obtain ⟨p,hlp,hps⟩ := exists_rat_btwn hlu.1
  obtain ⟨q,hsq,hqu⟩ := exists_rat_btwn hlu.2
  obtain ⟨a,ha,hell⟩ := hadm s hs
  have hE : 0 ≤ E := present_nonneg ha.le (affineField_bounded A B hA hB s) hell (hf 0)
  let e := E/fourierEnergyUnit
  obtain ⟨M,hM⟩ := exists_rat_gt e
  let I : ℚ × ℚ := (p,q)
  let K : ℚ × ℚ := (0,M)
  have hI : Icc (I.1 : ℝ) (I.2 : ℝ) ⊆ D :=
    fun t ht => hD ⟨hlp.trans_le ht.1,ht.2.trans_lt hqu⟩
  have hbad : ∃ e' ∈ Icc (K.1 : ℝ) (K.2 : ℝ), Flat (affineField A B s) (fourierEnergyUnit*e') := by
    refine ⟨e,⟨?_,hM.le⟩,?_⟩
    · simpa only [K,Rat.cast_zero,e] using div_nonneg hE fourierEnergyUnit_pos.le
    · change Flat (affineField A B s) (fourierEnergyUnit*(E/fourierEnergyUnit))
      rwa [mul_comm,div_mul_cancel₀ _ fourierEnergyUnit_pos.ne']
  have hfin : {t ∈ Icc (I.1 : ℝ) (I.2 : ℝ) | ¬ WindowGood (affineField A B) D K t}.Finite := by
    have h := affine_flatParameters_finite_on_window A B hA hB ho hc h0 hsym hadm hanchor
      (hps.trans hsq).le hI (show (0:ℝ) ≤ 0 by norm_num) (E₁ := fourierEnergyUnit*M)
    apply h.subset
    intro t ht
    obtain ⟨e',he',hflat⟩ : ∃ e' ∈ Icc (K.1 : ℝ) (K.2 : ℝ),
        Flat (affineField A B t) (fourierEnergyUnit*e') := by
      by_contra! hNo
      exact ht.2 ⟨hI ht.1,hNo⟩
    have he'₀ : 0 ≤ e' := by simpa only [K,Rat.cast_zero] using he'.1
    exact ⟨ht.1,fourierEnergyUnit*e',
      ⟨mul_nonneg fourierEnergyUnit_pos.le he'₀,
        mul_le_mul_of_nonneg_left he'.2 fourierEnergyUnit_pos.le⟩,hflat⟩
  obtain ⟨I',hI'⟩ := exists_isolatedWindowException_of_finite_bad
    (affineField A B) D (I := I) (K := K) ⟨hps,hsq⟩ hbad hfin
  exact ⟨I',K,hI'⟩

/-- A sound, locally complete computable rectangle checker makes every
exceptional parameter on the connected affine elliptic path computable. -/
theorem hasComputableSignedRationalName_of_affine_anchor (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) {D : Set ℝ}
    (ho : IsOpen D) (hc : IsPreconnected D) (h0 : (0:ℝ) ∈ D)
    (hsym : ∀ s x i j, affineField A B s x i j = affineField A B s x j i)
    (hadm : ∀ s ∈ D, ∃ a > 0, RealElliptic (affineField A B s) a)
    (hanchor : NoFlatOn A univ)
    (box : ℕ → EtaRationalRectangle) (pass : ℕ → Bool)
    (hsound : Sound box pass (affineField A B) D)
    (hcomplete : LocallyComplete box pass (affineField A B) D)
    (hcomp : ∀ I K : ℚ × ℚ, ComputablePred
      (fun p : ℕ × ℕ => exceptionCodeCheck box pass I K p.1 p.2 = true))
    {s E : ℝ} (hs : s ∈ D) (hf : Flat (affineField A B s) E) :
    HasComputableSignedRationalName s := by
  obtain ⟨I,K,hI⟩ := exists_isolatedWindowException_of_affine_anchor A B hA hB ho hc h0
    hsym hadm hanchor hs hf
  exact hasComputableSignedRationalName_of_isolatedWindowException box pass
    (affineField A B) D hsound hcomplete hI (hcomp I K)

end PeriodicAcoustic.UniformAffineCover
