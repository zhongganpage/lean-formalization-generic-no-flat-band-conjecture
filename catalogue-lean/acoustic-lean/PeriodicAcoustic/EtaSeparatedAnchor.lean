import PeriodicAcoustic.AffineCollisionContinuation
import PeriodicAcoustic.EtaCorner
import PeriodicAcoustic.SeparatedAnchor

/-! Transfer from the exact zero-amplitude anchor on the unmatched path. -/

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace PeriodicAcoustic.Inertia.R159

private def etaDirection (c : ℝ) : Field := fun x i j =>
  if i = j then
    if i = 0 then 0
    else if i = 1 then c * Class49.cosine (Class49.g 1 0 0) x
    else -(c * Class49.cosine (Class49.g 1 0 0) x)
  else 0

private theorem etaField_affine (c t : ℝ) : affineField (etaField 0) (etaDirection c) t = etaField (c*t) := by
  funext x i j
  by_cases h : i = j
  · subst j
    by_cases h₀ : i = 0 <;> by_cases h₁ : i = 1 <;>
      simp [affineField,etaField,etaDirection,h₀,h₁] <;> ring
  · simp [affineField,etaField,etaDirection,h]

private theorem etaDirection_bounded (c : ℝ) : BoundedField (etaDirection c) := by
  have h : etaDirection c = fun x i j => etaField c x i j - etaField 0 x i j := by
    funext x i j
    have ht := congrFun (congrFun (congrFun (etaField_affine c 1) x) i) j
    simp only [affineField,one_mul,mul_one] at ht
    linarith
  rw [h]
  obtain ⟨b,hb⟩ := (etaField_bounded c).bound
  obtain ⟨d,hd⟩ := (etaField_bounded 0).bound
  exact ⟨fun i j => ((etaField_bounded c).measurable i j).sub ((etaField_bounded 0).measurable i j),
    ⟨b+d, fun i j => by
      filter_upwards [hb i j,hd i j] with x hx hy
      exact (abs_sub _ _).trans (add_le_add hx hy)⟩⟩

private theorem etaField_elliptic_on_closed_segment (r : ℝ) (η : ℝ) (hη : |η| ≤ r) :
    RealElliptic (etaField η) (min (1/50) (1-r)) := by
  intro x v
  exact (mul_le_mul_of_nonneg_right (min_le_min_left _ (sub_le_sub_left hη 1))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (etaField_elliptic η x v)

private theorem etaField_elliptic_eventually (η : ℝ) (hη : |η| < 1) :
    ∀ᶠ t in 𝓝 η, ∃ a > 0, RealElliptic (etaField t) a := by
  have h : ∀ᶠ t in 𝓝 η, |t| < 1 := (isOpen_lt continuous_abs continuous_const).mem_nhds hη
  filter_upwards [h] with t ht
  exact ⟨_,lt_min (by norm_num) (sub_pos.mpr ht),etaField_elliptic t⟩

private theorem etaSegment_bad_countable {c : ℝ} (hc : |c| < 1) {k₀ k₁ : Phase}
    (hsep : SeparatedFibres (etaField 0) k₀ k₁) :
    {t ∈ Icc (-1 : ℝ) 0 | ¬ SeparatedFibres (etaField (c*t)) k₀ k₁}.Countable := by
  have hell (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) : |c*t| ≤ |c| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨ht.1,ht.2.trans zero_le_one⟩)
  have hs (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0) : ∀ᶠ t in 𝓝 s,
      ∃ b > 0, RealElliptic (affineField (etaField 0) (etaDirection c) t) b := by
    simp_rw [etaField_affine]
    exact ((continuous_const.mul continuous_id).continuousAt : ContinuousAt (fun t : ℝ => c*t) s).tendsto.eventually
      (etaField_elliptic_eventually (c*s) ((hell s hs).trans_lt hc))
  have h := affineCollisionParameters_countable_of_separated_endpoint (etaField 0) (etaDirection c)
    (etaField_bounded 0) (etaDirection_bounded c) (-1) 0 k₀ k₁
    (fun s => by rw [etaField_affine]; exact etaField_symmetric _)
    (a := min (1/50) (1-|c|)) (lt_min (by norm_num) (sub_pos.mpr hc))
    (fun s ht => by rw [etaField_affine]; exact etaField_elliptic_on_closed_segment _ _ (hell s ht)) hs
    (by simpa only [etaField_affine,mul_zero] using hsep)
  simpa only [etaField_affine] using h

/-- The exact path has countably many exceptional amplitudes, provided
the existing all-energy comparison for its zero-amplitude anchor. -/
theorem etaField_bad_countable_of_noFlat_anchor (hanchor : NoFlatOn (etaField 0) univ) :
    ∃ k : Phase, {η | |η| < 1 ∧ ¬ SeparatedFibres (etaField η) 0 k}.Countable := by
  obtain ⟨k,_,hsep⟩ := exists_separatedFibres_in_open_of_noFlat (etaField 0) (etaField_bounded 0)
    (etaField_symmetric 0) (by norm_num) (etaField_elliptic 0) hanchor 0 univ isOpen_univ univ_nonempty
  refine ⟨k,?_⟩
  let B (q : ℚ) := ((q : ℝ)*·) '' {t ∈ Icc (-1 : ℝ) 0 | ¬ SeparatedFibres (etaField ((q : ℝ)*t)) 0 k}
  have hB (q : ℚ) : (if |(q : ℝ)| < 1 then B q else ∅).Countable := by
    split
    · exact (etaSegment_bad_countable ‹_› hsep).image _
    · simp
  apply (countable_iUnion hB).mono
  rintro η ⟨hη,hbad⟩
  obtain ⟨r, hrη, hr₁⟩ := exists_rat_btwn hη
  have hr : 0 < (r : ℝ) := (abs_nonneg η).trans_lt hrη
  let q : ℚ := if η ≤ 0 then r else -r
  have hq_abs : |(q : ℝ)| = (r : ℝ) := by
    by_cases h : η ≤ 0 <;> simp [q,h,abs_of_pos hr]
  have hq₀ : (q : ℝ) ≠ 0 := fun hz => by rw [hz,abs_zero] at hq_abs; exact hr.ne' hq_abs.symm
  have ht₀ : η / (q : ℝ) ≤ 0 := by
    by_cases h : η ≤ 0
    · simpa [q,h] using div_nonpos_of_nonpos_of_nonneg h hr.le
    · simpa [q,h] using div_nonpos_of_nonneg_of_nonpos (le_of_not_ge h) (neg_nonpos.mpr hr.le)
  have ht₁ : (-1 : ℝ) ≤ η / (q : ℝ) := by
    have h : |η| / (r : ℝ) ≤ 1 := (div_le_iff₀ hr).mpr (by simpa using hrη.le)
    rw [← hq_abs, ← abs_div] at h
    exact (abs_le.mp h).1
  have he : (q : ℝ) * (η/(q : ℝ)) = η := by field_simp
  refine mem_iUnion.mpr ⟨q, ?_⟩
  simp only [hq_abs.trans_lt hr₁, ite_true]
  exact ⟨η/(q : ℝ),⟨⟨ht₁,ht₀⟩,he.symm ▸ hbad⟩,he⟩

/-- The existing all-energy result for the original Class 49 tensor
implies the countability and the compact-window assertions of Class 102. -/
theorem etaField_generic_of_class49_noFlat (hanchor : NoFlatOn Class49.tensor.field univ) :
    {η | |η| < 1 ∧ ¬ NoFlatOn (etaField η) univ}.Countable ∧
      ∀ η₀ η₁ M : ℝ, Icc η₀ η₁ ⊆ {η : ℝ | |η| < 1} →
        {η ∈ Icc η₀ η₁ | ¬ NoFlatOn (etaField η) (Iic M)}.Finite := by
  have he₀ : etaField 0 = Class49.tensor.field := by
    funext x i j
    rw [Class49.field_eq]
    by_cases h : i = j <;> simp [etaField,h]
  obtain ⟨k,hk⟩ := etaField_bad_countable_of_noFlat_anchor (he₀.symm ▸ hanchor)
  refine ⟨hk.mono ?_,?_⟩
  · rintro η ⟨hη,hbad⟩
    exact ⟨hη, fun h => hbad h.noFlatOn⟩
  intro η₀ η₁ M hI
  let W := Icc η₀ η₁ ×ˢ Icc 0 M
  let J := {η : ℝ | |η| < 1}
  have hJ : IsOpen J := isOpen_lt continuous_abs continuous_const
  have hf (η : ℝ) : affineField (etaField 0) (etaDirection 1) η = etaField η := by
    rw [etaField_affine,one_mul]
  have hcount : {η ∈ J | ∃ E, Present (affineField (etaField 0) (etaDirection 1) η) 0 E ∧
      Present (affineField (etaField 0) (etaDirection 1) η) k E}.Countable := by
    apply hk.mono
    rintro η ⟨hη,E,h₀,h₁⟩
    exact ⟨hη, fun h => h E ⟨by simpa only [hf] using h₀,by simpa only [hf] using h₁⟩⟩
  have hc := affine_two_phase_collision_finite_on_compact (etaField 0) (etaDirection 1)
    (etaField_bounded 0) (etaDirection_bounded 1) 0 k (K := W) (isCompact_Icc.prod isCompact_Icc)
    (J := J) (fun p hp => hJ.mem_nhds (hI hp.1)) (fun _ hp => hp.2.1)
    (fun η hη => by rw [hf]; exact ⟨_,lt_min (by norm_num) (sub_pos.mpr hη),etaField_elliptic η⟩)
    (fun η _ => by rw [hf]; exact etaField_symmetric η) hcount
  apply hc.subset
  rintro η ⟨hη,hbad⟩
  rw [noFlatOn_iff_not_flat] at hbad
  push Not at hbad
  obtain ⟨E,hE,hflat⟩ := hbad
  have ha : 0 < min (1/50 : ℝ) (1-|η|) := lt_min (by norm_num) (sub_pos.mpr (hI hη))
  have hE₀ := present_nonneg ha.le (etaField_bounded η) (etaField_elliptic η) (hflat 0)
  exact ⟨(η,E),⟨⟨hη,hE₀,hE⟩,by simpa only [hf] using hflat 0,by simpa only [hf] using hflat k⟩,rfl⟩

end PeriodicAcoustic.Inertia.R159
