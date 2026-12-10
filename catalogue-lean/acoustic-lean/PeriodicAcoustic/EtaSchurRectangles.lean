import PeriodicAcoustic.EtaRationalSchur
import PeriodicAcoustic.AffineRellichInputs
import PeriodicAcoustic.AffineCollisionSet

/-! For the literal unmatched field, rational real phases omit closed
rectangles around all nonflat parameter–energy points. Energies in the
rectangles are normalized by `fourierEnergyUnit`. -/

noncomputable section

open Set Filter UnitAddTorus ContinuousLinearMap
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Inertia.R159

attribute [local instance] circleHaarMeasureSpace

private def etaAffineDirection : Field := fun x i j => etaField 1 x i j - etaField 0 x i j

private theorem etaAffineDirection_bounded : BoundedField etaAffineDirection := by
  obtain ⟨b, hb⟩ := (etaField_bounded 1).bound
  obtain ⟨d, hd⟩ := (etaField_bounded 0).bound
  refine ⟨fun i j => ((etaField_bounded 1).measurable i j).sub ((etaField_bounded 0).measurable i j),
    ⟨b+d, fun i j => ?_⟩⟩
  filter_upwards [hb i j, hd i j] with x hx hy
  exact (abs_sub _ _).trans (add_le_add hx hy)

private theorem etaField_eq_affine (η : ℝ) : etaField η = affineField (etaField 0) etaAffineDirection η := by
  funext x i j
  by_cases h : i = j
  · subst j
    by_cases h₀ : i = 0 <;> by_cases h₁ : i = 1 <;>
      simp [affineField, etaField, etaAffineDirection, h₀, h₁]
    ring
  · simp [affineField, etaField, etaAffineDirection, h]

private theorem fieldEntryCLM_congr {A B : Field} (h : A = B) (hA : BoundedField A) (hB : BoundedField B)
    (i j : Fin 3) : fieldEntryCLM A hA i j = fieldEntryCLM B hB i j := by
  subst B
  rfl

set_option maxHeartbeats 1500000 in
/-- The physical graph pencil is jointly continuous in amplitude and
normalized energy, at every fixed real phase. -/
theorem continuous_etaField_formPencil (k : Phase) :
    Continuous (fun p : ℝ × ℝ => formPencil (etaField p.1) (etaField_bounded p.1)
      (fourierEnergyUnit * p.2) k) := by
  have hc (i j : Fin 3) : Continuous (fun η => fieldEntryCLM (etaField η) (etaField_bounded η) i j) := by
    have he : (fun η => fieldEntryCLM (etaField η) (etaField_bounded η) i j) =
        fun η => fieldEntryCLM (affineField (etaField 0) etaAffineDirection η)
          (affineField_bounded _ _ (etaField_bounded 0) etaAffineDirection_bounded η) i j :=
      funext fun η => fieldEntryCLM_congr (etaField_eq_affine η) _ _ i j
    rw [he]
    exact continuous_affineField_entry (etaField 0) etaAffineDirection (etaField_bounded 0)
      etaAffineDirection_bounded i j
  unfold formPencil
  refine Continuous.sub (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_) ?_
  · exact continuous_const.clm_comp (((hc i j).comp continuous_fst).clm_comp continuous_const)
  · exact (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)).smul continuous_const

/-- Throughout the open admissible amplitude range, omission at a fixed
real phase is open jointly in amplitude and normalized energy. -/
theorem isOpen_etaField_omission (k : Phase) :
    IsOpen {p : ℝ × ℝ | |p.1| < 1 ∧ ¬ Present (etaField p.1) k (fourierEnergyUnit * p.2)} := by
  let P (p : ℝ × ℝ) := formPencil (etaField p.1) (etaField_bounded p.1) (fourierEnergyUnit * p.2) k
  have hEq : {p : ℝ × ℝ | |p.1| < 1 ∧ ¬ Present (etaField p.1) k (fourierEnergyUnit * p.2)} =
      {p : ℝ × ℝ | |p.1| < 1} ∩ P ⁻¹' {T | IsUnit T} := by
    ext p
    change (_ ∧ _) ↔ _ ∧ IsUnit (P p)
    refine and_congr_right fun hη => ?_
    exact (isUnit_formPencil_iff_omitted (etaField p.1) (etaField_bounded p.1) _
      (lt_min (by norm_num) (sub_pos.mpr hη)) (etaField_elliptic p.1) _ k).symm
  rw [hEq]
  exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((Units.isOpen (R := formGraph 0 →L[ℂ] formGraph 0)).preimage (continuous_etaField_formPencil k))

/-- Endpoints and a normalized real rational phase for an omission box. -/
structure EtaRationalRectangle where
  amplitudeLo : ℚ
  amplitudeHi : ℚ
  energyLo : ℚ
  energyHi : ℚ
  phase : Fin 3 → ℚ

namespace EtaRationalRectangle

def amplitudeInterior (c : EtaRationalRectangle) : Set ℝ := Ioo (c.amplitudeLo : ℝ) (c.amplitudeHi : ℝ)

def amplitudeInterval (c : EtaRationalRectangle) : Set ℝ := Icc (c.amplitudeLo : ℝ) (c.amplitudeHi : ℝ)

def energyInterior (c : EtaRationalRectangle) : Set ℝ := Ioo (c.energyLo : ℝ) (c.energyHi : ℝ)

def energyInterval (c : EtaRationalRectangle) : Set ℝ := Icc (c.energyLo : ℝ) (c.energyHi : ℝ)

def interior (c : EtaRationalRectangle) : Set (ℝ × ℝ) := c.amplitudeInterior ×ˢ c.energyInterior

def rectangle (c : EtaRationalRectangle) : Set (ℝ × ℝ) := c.amplitudeInterval ×ˢ c.energyInterval

theorem isOpen_interior (c : EtaRationalRectangle) : IsOpen c.interior := isOpen_Ioo.prod isOpen_Ioo

theorem interior_subset_rectangle (c : EtaRationalRectangle) : c.interior ⊆ c.rectangle :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-- The fixed phase omits the whole closed box, including its boundaries. -/
def Valid (c : EtaRationalRectangle) : Prop := c.rectangle ⊆
  {p | |p.1| < 1 ∧ ¬ Present (etaField p.1) (normalizedRationalRealPhase c.phase) (fourierEnergyUnit * p.2)}

end EtaRationalRectangle

private theorem exists_rat_Icc_in_nhds {x : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    ∃ l h : ℚ, x ∈ Ioo (l : ℝ) (h : ℝ) ∧ Icc (l : ℝ) (h : ℝ) ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨l, hal, hlx⟩ := exists_rat_btwn (sub_lt_self x hr)
  obtain ⟨h, hxh, hhb⟩ := exists_rat_btwn (lt_add_of_pos_right x hr)
  refine ⟨l, h, ⟨hlx, hxh⟩, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hal, hy.1], by linarith only [hhb, hy.2]⟩

/-- Any admissible omitted point at a fixed rational phase is strictly
inside a rational closed box omitted at that same phase. -/
theorem etaField_exists_rational_rectangle_of_omitted {η e : ℝ} (hη : |η| < 1)
    (q : Fin 3 → ℚ) (homit : ¬ Present (etaField η) (normalizedRationalRealPhase q) (fourierEnergyUnit * e)) :
    ∃ c : EtaRationalRectangle, c.phase = q ∧ c.Valid ∧ (η,e) ∈ c.interior := by
  have hnear : {p : ℝ × ℝ | |p.1| < 1 ∧ ¬ Present (etaField p.1)
      (normalizedRationalRealPhase q) (fourierEnergyUnit * p.2)} ∈ 𝓝 (η,e) :=
    (isOpen_etaField_omission (normalizedRationalRealPhase q)).mem_nhds ⟨hη, homit⟩
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨l,h,hη',hlh⟩ := exists_rat_Icc_in_nhds hU
  obtain ⟨a,b,he',hab⟩ := exists_rat_Icc_in_nhds hV
  exact ⟨⟨l,h,a,b,q⟩,rfl,(prod_mono hlh hab).trans hUV,⟨hη',he'⟩⟩

/-- The rational box interiors cover precisely the admissible nonflat
amplitude–energy pairs. -/
theorem etaField_nonflat_iff_exists_rectangle (η e : ℝ) :
    (|η| < 1 ∧ ¬ Flat (etaField η) (fourierEnergyUnit * e)) ↔
      ∃ c : EtaRationalRectangle, c.Valid ∧ (η,e) ∈ c.interior := by
  constructor
  · rintro ⟨hη,hflat⟩
    obtain ⟨q, hq⟩ := exists_rationalRealPhase_omission_of_not_flat (etaField η) (etaField_bounded η)
      (lt_min (by norm_num) (sub_pos.mpr hη)) (etaField_elliptic η) _ hflat
    obtain ⟨c,_,hc,hp⟩ := etaField_exists_rational_rectangle_of_omitted hη q hq
    exact ⟨c,hc,hp⟩
  · rintro ⟨c,hc,hp⟩
    have h := hc (c.interior_subset_rectangle hp)
    exact ⟨h.1, fun hf => h.2 (hf _)⟩

/-- Any compact set of admissible nonflat pairs has a finite rectangle
cover. Every rectangle carries one rational phase for its full closure. -/
theorem etaField_noFlatOn_compactPair_iff_finite_rectangles {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    (∀ p ∈ K, |p.1| < 1 ∧ ¬ Flat (etaField p.1) (fourierEnergyUnit * p.2)) ↔
      ∃ T : Finset {c : EtaRationalRectangle // c.Valid}, K ⊆ ⋃ c ∈ T, c.1.interior := by
  classical
  constructor
  · intro h
    have hcover : K ⊆ ⋃ c : {c : EtaRationalRectangle // c.Valid}, c.1.interior := by
      intro p hp
      obtain ⟨c,hc,hcp⟩ := (etaField_nonflat_iff_exists_rectangle _ _).mp (h p hp)
      exact mem_iUnion.mpr ⟨⟨c,hc⟩,hcp⟩
    exact hK.elim_finite_subcover _ (fun c => c.1.isOpen_interior) hcover
  · rintro ⟨T,hT⟩ p hp
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hT hp)
    obtain ⟨_, hc⟩ := mem_iUnion.mp hc
    exact (etaField_nonflat_iff_exists_rectangle _ _).mpr ⟨c.1,c.2,hc⟩

/-- If a single admissible amplitude is good throughout a compact energy
window, a strictly containing rational amplitude interval is covered by
a finite rational phase panel together with that entire energy window.
The amplitude interval can be confined to any prescribed neighborhood. -/
theorem etaField_exists_closed_amplitude_panel {η : ℝ} {U K : Set ℝ}
    (hU : U ∈ 𝓝 η) (hη : |η| < 1) (hK : IsCompact K)
    (hgood : ∀ e ∈ K, ¬ Flat (etaField η) (fourierEnergyUnit * e)) :
    ∃ l r : ℚ, η ∈ Ioo (l : ℝ) (r : ℝ) ∧ Icc (l : ℝ) (r : ℝ) ⊆ U ∧
      ∃ T : Finset {c : EtaRationalRectangle // c.Valid},
        Icc (l : ℝ) (r : ℝ) ×ˢ K ⊆ ⋃ c ∈ T, c.1.interior := by
  have hwindow : ∀ᶠ η' in 𝓝 η, ∀ e ∈ K, |η'| < 1 ∧ ¬ Flat (etaField η') (fourierEnergyUnit * e) := by
    apply hK.eventually_forall_of_forall_eventually
    intro e he
    obtain ⟨c,hc,hp⟩ := (etaField_nonflat_iff_exists_rectangle η e).mp ⟨hη,hgood e he⟩
    have hnear : ∀ᶠ p in 𝓝 (η,e), p ∈ c.interior := c.isOpen_interior.mem_nhds hp
    exact hnear.mono (fun p hp' => (etaField_nonflat_iff_exists_rectangle p.1 p.2).mpr ⟨c,hc,hp'⟩)
  let W := {η' : ℝ | ∀ e ∈ K, |η'| < 1 ∧ ¬ Flat (etaField η') (fourierEnergyUnit * e)}
  obtain ⟨l,r,hlr,hsub⟩ := exists_rat_Icc_in_nhds (inter_mem hU (show W ∈ 𝓝 η from hwindow))
  refine ⟨l,r,hlr,fun _ hx => (hsub hx).1,?_⟩
  exact (etaField_noFlatOn_compactPair_iff_finite_rectangles (isCompact_Icc.prod hK)).mp
    (fun p hp => (hsub hp.1).2 p.2 hp.2)

private abbrev EtaGraphOperator := formGraph 0 →L[ℂ] formGraph 0

private def etaPencil (k : Phase) (η e : ℝ) : EtaGraphOperator :=
  formPencil (etaField η) (etaField_bounded η) (fourierEnergyUnit * e) k

private def etaAmplitudeSlope (k : Phase) : EtaGraphOperator :=
  formPencil etaAffineDirection etaAffineDirection_bounded 0 k

private def etaEnergySlope : EtaGraphOperator :=
  -((fourierEnergyUnit : ℂ) • (formGraphValue 0).adjoint.comp (formGraphValue 0))

private theorem etaPencil_affine_amplitude (k : Phase) (η e : ℝ) :
    etaPencil k η e = etaPencil k 0 e + (η : ℂ) • etaAmplitudeSlope k := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  unfold etaPencil etaAmplitudeSlope
  rw [add_apply, smul_apply, inner_add_right, inner_smul_right, inner_formPencil_physical,
    inner_formPencil_physical, inner_formPencil_physical, etaField_eq_affine η,
    affineField_weakForm (etaField 0) etaAffineDirection (etaField_bounded 0) etaAffineDirection_bounded]
  push_cast
  ring

private theorem etaPencil_affine_energy (k : Phase) (η e : ℝ) :
    etaPencil k η e = etaPencil k η 0 + (e : ℂ) • etaEnergySlope := by
  simp only [etaPencil, etaEnergySlope, formPencil, mul_zero, Complex.ofReal_zero, zero_smul, sub_zero,
    Complex.ofReal_mul, smul_neg, ← smul_smul, ← sub_eq_add_neg]
  rw [smul_comm (fourierEnergyUnit : ℂ) (e : ℂ)]

/-- The graph norm of the defect of a fixed approximate left inverse is
convex along each of the rectangle's parameter directions. -/
def etaLeftInverseDefect (k : Phase) (B : EtaGraphOperator) (η e : ℝ) : ℝ :=
  ‖(1 : EtaGraphOperator) - B * etaPencil k η e‖

private theorem etaLeftInverseDefect_le_corners (k : Phase) (B : EtaGraphOperator)
    {l r a b η e : ℝ} (hη : η ∈ Icc l r) (he : e ∈ Icc a b) :
    etaLeftInverseDefect k B η e ≤
      max (max (etaLeftInverseDefect k B l a) (etaLeftInverseDefect k B l b))
        (max (etaLeftInverseDefect k B r a) (etaLeftInverseDefect k B r b)) := by
  let d (t E : ℝ) := (1 : EtaGraphOperator) - B * etaPencil k t E
  have hMul (s : ℂ) (T : EtaGraphOperator) : B * (s • T) = s • (B * T) := B.comp_smul s T
  have hA (E t : ℝ) : d t E = d 0 E + (t : ℂ) • (-(B * etaAmplitudeSlope k)) := by
    simp only [d, etaPencil_affine_amplitude k t E, mul_add, hMul, smul_neg]
    abel
  have hE (t E : ℝ) : d t E = d t 0 + (E : ℂ) • (-(B * etaEnergySlope)) := by
    simp only [d, etaPencil_affine_energy k t E, mul_add, hMul, smul_neg]
    abel
  have hE' (t : ℝ) : ‖d t e‖ ≤ max ‖d t a‖ ‖d t b‖ :=
    ComplexResidual.norm_at_energy_le_endpoints (d t) _ (hE t) he
  exact (ComplexResidual.norm_at_energy_le_endpoints (fun t => d t e) _ (hA e) hη).trans
    (max_le_max (hE' l) (hE' r))

private theorem etaField_omitted_of_left_inverse_defect {k : Phase} {B : EtaGraphOperator} {η e : ℝ}
    (h : etaLeftInverseDefect k B η e < 1) : ¬ Present (etaField η) k (fourierEnergyUnit * e) := by
  have hu : IsUnit (B * etaPencil k η e) := by
    have hd := (Units.oneSub ((1 : EtaGraphOperator) - B * etaPencil k η e) h).isUnit
    change IsUnit ((1 : EtaGraphOperator) - (1 - B * etaPencil k η e)) at hd
    simpa only [sub_sub_cancel] using hd
  intro hp
  obtain ⟨u, hu₀, huz⟩ := (present_iff_formPencil_kernel _ (etaField_bounded η) _ k).mp hp
  apply hu₀
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  change B (etaPencil k η e u) = B (etaPencil k η e 0)
  rw [show etaPencil k η e u = 0 from huz, (etaPencil k η e).map_zero]

/-- A fixed approximate left inverse with defect strictly below one at
all four corners proves real fibre omission across the whole rectangle. -/
theorem etaField_omitted_on_rectangle_of_corner_defects (k : Phase) (B : EtaGraphOperator)
    {l r a b : ℝ}
    (hla : etaLeftInverseDefect k B l a < 1) (hlb : etaLeftInverseDefect k B l b < 1)
    (hra : etaLeftInverseDefect k B r a < 1) (hrb : etaLeftInverseDefect k B r b < 1) :
    ∀ η ∈ Icc l r, ∀ e ∈ Icc a b, ¬ Present (etaField η) k (fourierEnergyUnit * e) := by
  intro η hη e he
  exact etaField_omitted_of_left_inverse_defect ((etaLeftInverseDefect_le_corners k B hη he).trans_lt
    (max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨hla,hlb⟩,max_lt_iff.mpr ⟨hra,hrb⟩⟩))

namespace EtaRationalRectangle

/-- A valid rectangle can be witnessed by graph-norm estimates for one
approximate left inverse. All four designated inputs are rational. -/
def HasCornerDefects (c : EtaRationalRectangle) : Prop :=
  -1 < c.amplitudeLo ∧ c.amplitudeHi < 1 ∧
    ∃ B : EtaGraphOperator,
      let D := etaLeftInverseDefect (normalizedRationalRealPhase c.phase) B
      D c.amplitudeLo c.energyLo < 1 ∧ D c.amplitudeLo c.energyHi < 1 ∧
      D c.amplitudeHi c.energyLo < 1 ∧ D c.amplitudeHi c.energyHi < 1

theorem valid_of_hasCornerDefects {c : EtaRationalRectangle} (h : c.HasCornerDefects) : c.Valid := by
  obtain ⟨hl,hr,B,hl₀,hl₁,hr₀,hr₁⟩ := h
  intro p hp
  have hl' : (-1 : ℝ) < (c.amplitudeLo : ℝ) := by exact_mod_cast hl
  have hr' : (c.amplitudeHi : ℝ) < (1 : ℝ) := by exact_mod_cast hr
  refine ⟨abs_lt.mpr ⟨hl'.trans_le hp.1.1,hp.1.2.trans_lt hr'⟩,?_⟩
  exact etaField_omitted_on_rectangle_of_corner_defects _ B hl₀ hl₁ hr₀ hr₁ p.1 hp.1 p.2 hp.2

end EtaRationalRectangle

private theorem continuous_etaLeftInverseDefect (k : Phase) (B : EtaGraphOperator) :
    Continuous (fun p : ℝ × ℝ => etaLeftInverseDefect k B p.1 p.2) := by
  have hcB : Continuous (fun _ : ℝ × ℝ => B) := continuous_const
  have hcP : Continuous (fun p : ℝ × ℝ => etaPencil k p.1 p.2) := continuous_etaField_formPencil k
  have hcC : Continuous (fun p : ℝ × ℝ => B.comp (etaPencil k p.1 p.2)) := hcB.clm_comp hcP
  have hcOne : Continuous (fun _ : ℝ × ℝ => (1 : EtaGraphOperator)) := continuous_const
  have hnorm : Continuous (norm : EtaGraphOperator → ℝ) :=
    @continuous_norm EtaGraphOperator
      (ContinuousLinearMap.toSeminormedAddCommGroup : SeminormedAddCommGroup EtaGraphOperator).toSeminormedAddGroup
  exact hnorm.comp (hcOne.sub hcC)

private theorem exists_box_of_admissible_nhds {η e : ℝ} {S : Set (ℝ × ℝ)}
    (hη : |η| < 1) (hnear : S ∈ 𝓝 (η,e)) :
    ∃ l r a b : ℚ, (-1 : ℝ) < (l : ℝ) ∧ (r : ℝ) < (1 : ℝ) ∧
      η ∈ Ioo (l : ℝ) (r : ℝ) ∧ e ∈ Ioo (a : ℝ) (b : ℝ) ∧
      Icc (l : ℝ) (r : ℝ) ×ˢ Icc (a : ℝ) (b : ℝ) ⊆ S := by
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp hnear
  have hA : Ioo (-1 : ℝ) 1 ∈ 𝓝 η := isOpen_Ioo.mem_nhds (abs_lt.mp hη)
  obtain ⟨l,r,hlr,hsub⟩ := exists_rat_Icc_in_nhds (inter_mem hV hA)
  obtain ⟨a,b,hab,hsub'⟩ := exists_rat_Icc_in_nhds hW
  have hlr' : (l : ℝ) ≤ (r : ℝ) := (hlr.1.trans hlr.2).le
  refine ⟨l,r,a,b,(hsub (left_mem_Icc.mpr hlr')).2.1,(hsub (right_mem_Icc.mpr hlr')).2.2,hlr,hab,?_⟩
  exact (prod_mono (fun _ hl => (hsub hl).1) hsub').trans hVW

section
attribute [local irreducible] etaLeftInverseDefect

private theorem exists_rectangle_of_defect_nhds {η e : ℝ} (hη : |η| < 1) (q : Fin 3 → ℚ)
    (B : EtaGraphOperator)
    (hnear : {p : ℝ × ℝ | etaLeftInverseDefect (normalizedRationalRealPhase q) B p.1 p.2 < 1} ∈ 𝓝 (η,e)) :
    ∃ c : EtaRationalRectangle, c.phase = q ∧ c.HasCornerDefects ∧ (η,e) ∈ c.interior := by
  let D := etaLeftInverseDefect (normalizedRationalRealPhase q) B
  let S : Set (ℝ × ℝ) := {p | D p.1 p.2 < 1}
  obtain ⟨l,r,a,b,hL,hR,hlr,hab,hbox⟩ := exists_box_of_admissible_nhds hη (show S ∈ 𝓝 (η,e) from hnear)
  have hlr' : (l : ℝ) ≤ (r : ℝ) := (hlr.1.trans hlr.2).le
  have hab' : (a : ℝ) ≤ (b : ℝ) := (hab.1.trans hab.2).le
  have hd (s t : ℚ) (hs : (s : ℝ) ∈ Icc (l : ℝ) (r : ℝ)) (ht : (t : ℝ) ∈ Icc (a : ℝ) (b : ℝ)) :
      D s t < 1 := hbox (show ((s : ℝ),(t : ℝ)) ∈ _ from ⟨hs,ht⟩)
  have hL' : (-1 : ℚ) < l := Rat.cast_lt.mp (by simpa only [Rat.cast_neg, Rat.cast_one] using hL)
  have hR' : r < (1 : ℚ) := Rat.cast_lt.mp (by simpa only [Rat.cast_one] using hR)
  have hl : (l : ℝ) ∈ Icc (l : ℝ) (r : ℝ) := left_mem_Icc.mpr hlr'
  have hr : (r : ℝ) ∈ Icc (l : ℝ) (r : ℝ) := right_mem_Icc.mpr hlr'
  have ha : (a : ℝ) ∈ Icc (a : ℝ) (b : ℝ) := left_mem_Icc.mpr hab'
  have hb : (b : ℝ) ∈ Icc (a : ℝ) (b : ℝ) := right_mem_Icc.mpr hab'
  refine ⟨⟨l,r,a,b,q⟩,rfl,?_,⟨hlr,hab⟩⟩
  unfold EtaRationalRectangle.HasCornerDefects
  dsimp only
  refine ⟨hL',hR',B,?_,?_,?_,?_⟩
  · exact hd l a hl ha
  · exact hd l b hl hb
  · exact hd r a hr ha
  · exact hd r b hr hb

end

set_option maxHeartbeats 1300000 in
/-- Every omitted point at a rational phase lies inside a rational box
whose four corner defect bounds are strict. The inverse at the center
is an admissible choice of the approximate left inverse. -/
theorem etaField_exists_cornerDefect_rectangle_of_omitted {η e : ℝ} (hη : |η| < 1)
    (q : Fin 3 → ℚ) (homit : ¬ Present (etaField η) (normalizedRationalRealPhase q) (fourierEnergyUnit * e)) :
    ∃ c : EtaRationalRectangle, c.phase = q ∧ c.HasCornerDefects ∧ (η,e) ∈ c.interior := by
  let k := normalizedRationalRealPhase q
  have hunit : IsUnit (etaPencil k η e) :=
    (isUnit_formPencil_iff_omitted _ (etaField_bounded η) _ (lt_min (by norm_num) (sub_pos.mpr hη))
      (etaField_elliptic η) _ k).mpr homit
  obtain ⟨U,hU⟩ := hunit
  let B : EtaGraphOperator := ↑U⁻¹
  have hInv : B * etaPencil k η e = 1 := by rw [← hU]; simp [B]
  have hsmall : etaLeftInverseDefect k B η e < 1 := by
    rw [etaLeftInverseDefect, hInv, sub_self, ContinuousLinearMap.opNorm_zero]
    exact zero_lt_one
  have hnear : {p : ℝ × ℝ | etaLeftInverseDefect k B p.1 p.2 < 1} ∈ 𝓝 (η,e) :=
    (isOpen_lt (continuous_etaLeftInverseDefect k B) continuous_const).mem_nhds hsmall
  exact exists_rectangle_of_defect_nhds hη q B hnear

/-- The same finite cover characterization holds with operator-norm
corner defects as the witnesses for every closed rectangle. -/
theorem etaField_noFlatOn_compactPair_iff_finite_cornerDefect_rectangles {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    (∀ p ∈ K, |p.1| < 1 ∧ ¬ Flat (etaField p.1) (fourierEnergyUnit * p.2)) ↔
      ∃ T : Finset {c : EtaRationalRectangle // c.HasCornerDefects}, K ⊆ ⋃ c ∈ T, c.1.interior := by
  classical
  constructor
  · intro h
    apply hK.elim_finite_subcover (fun c : {c : EtaRationalRectangle // c.HasCornerDefects} => c.1.interior)
      (fun c => c.1.isOpen_interior)
    intro p hp
    obtain ⟨hη, hmiss⟩ := h p hp
    obtain ⟨q,hq⟩ := exists_rationalRealPhase_omission_of_not_flat (etaField p.1) (etaField_bounded p.1)
      (lt_min (by norm_num) (sub_pos.mpr hη)) (etaField_elliptic p.1) _ hmiss
    obtain ⟨c,_,hc,hcp⟩ := etaField_exists_cornerDefect_rectangle_of_omitted hη q hq
    exact mem_iUnion.mpr ⟨⟨c,hc⟩,hcp⟩
  · rintro ⟨T,hT⟩ p hp
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hT hp)
    obtain ⟨_,hc⟩ := mem_iUnion.mp hc
    exact (etaField_nonflat_iff_exists_rectangle _ _).mpr
      ⟨c.1,EtaRationalRectangle.valid_of_hasCornerDefects c.2,hc⟩

/-- Every admissible window-good amplitude lies strictly inside a rational
amplitude interval carrying a finite panel of strict corner defect tests. -/
theorem etaField_exists_closed_amplitude_cornerDefect_panel {η : ℝ} {U K : Set ℝ}
    (hU : U ∈ 𝓝 η) (hη : |η| < 1) (hK : IsCompact K)
    (hgood : ∀ e ∈ K, ¬ Flat (etaField η) (fourierEnergyUnit * e)) :
    ∃ l r : ℚ, η ∈ Ioo (l : ℝ) (r : ℝ) ∧ Icc (l : ℝ) (r : ℝ) ⊆ U ∧
      ∃ T : Finset {c : EtaRationalRectangle // c.HasCornerDefects},
        Icc (l : ℝ) (r : ℝ) ×ˢ K ⊆ ⋃ c ∈ T, c.1.interior := by
  obtain ⟨l,r,hη',hlr,T,hT⟩ := etaField_exists_closed_amplitude_panel hU hη hK hgood
  have hK' : IsCompact (Icc (l : ℝ) (r : ℝ) ×ˢ K) := isCompact_Icc.prod hK
  refine ⟨l,r,hη',hlr,(etaField_noFlatOn_compactPair_iff_finite_cornerDefect_rectangles hK').mp ?_⟩
  exact (etaField_noFlatOn_compactPair_iff_finite_rectangles hK').mpr ⟨T,hT⟩

/-- The known low-energy corner bound gives an explicit rational
certificate at every closed admissible amplitude interval. -/
theorem etaCornerRectangle_valid {l r a b : ℚ} (hl : -1 < l) (hr : r < 1) (hb : b < 101/200) :
    (EtaRationalRectangle.mk l r a b (fun _ => 1/2)).Valid := by
  intro p hp
  have hl' : (-1 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hr' : (r : ℝ) < (1 : ℝ) := by exact_mod_cast hr
  have hb' : (b : ℝ) < (101/200 : ℝ) := by
    have h : (b : ℝ) < ((101/200 : ℚ) : ℝ) := Rat.cast_lt.mpr hb
    norm_num at h ⊢
    exact h
  have hη : |p.1| < 1 := abs_lt.mpr ⟨hl'.trans_le hp.1.1,hp.1.2.trans_lt hr'⟩
  refine ⟨hη,?_⟩
  have hq : normalizedRationalRealPhase (fun _ => 1/2) = corner := by
    funext j
    norm_num [normalizedRationalRealPhase, physicalPhase, corner]
    ring
  change ¬ Present (etaField p.1) (normalizedRationalRealPhase (fun _ => 1/2)) (fourierEnergyUnit * p.2)
  rw [hq]
  exact etaField_omitted_corner p.1 hη.le p.2 (hp.2.2.trans_lt hb')

end PeriodicAcoustic.Inertia.R159
