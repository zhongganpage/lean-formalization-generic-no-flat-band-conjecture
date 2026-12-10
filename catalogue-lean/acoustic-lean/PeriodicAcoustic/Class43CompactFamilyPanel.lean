import PeriodicAcoustic.CompactWindowStability
import PeriodicAcoustic.FiniteFourierArrays
import PeriodicAcoustic.PhysicalCompactGapPanel
import PeriodicAcoustic.RationalSchurPhaseSelection

/-! Class 43 compact coefficient families. Each phase is physical with
rational normalized Fourier coordinates. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

namespace Class43

set_option backward.isDefEq.respectTransparency false

local instance graphNormedSpace : NormedSpace ℂ (formGraph 0) :=
  (Submodule.innerProductSpace (formGraph 0)).toNormedSpace

local instance lowNormedSpace (S : Finset Index) : NormedSpace ℂ (lowGraph 0 S) :=
  (Submodule.innerProductSpace (lowGraph 0 S)).toNormedSpace

local instance exteriorNormedSpace (S : Finset Index) : NormedSpace ℂ (exteriorGraph 0 S) :=
  (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace

abbrev RationalPhase := Fin 3 → ℚ
abbrev GraphEnd := formGraph 0 →L[ℂ] formGraph 0

/-- One phase and one fixed left-inverse trial that can be reused on a
neighborhood of the coefficient and energy where it was chosen. -/
abbrev InverseTrial := RationalPhase × GraphEnd

def inverseTrialMargin (A : Field) (hA : BoundedField A) (E : ℝ) (w : InverseTrial) : ℝ :=
  1 - ‖1-w.2*formPencil A hA E (normalizedRationalRealPhase w.1)‖

theorem inverseTrialMargin_omits (A : Field) (hA : BoundedField A) (E : ℝ) (w : InverseTrial)
    (h : 0 < inverseTrialMargin A hA E w) : ¬ Present A (normalizedRationalRealPhase w.1) E := by
  intro hp
  obtain ⟨u,hu,hzero⟩ := (present_iff_formPencil_kernel A hA E _).mp hp
  let T := formPencil A hA E (normalizedRationalRealPhase w.1)
  have hdef : (1-w.2*T) u = u := by
    rw [sub_apply,one_apply_eq_self,mul_apply_eq_comp,hzero,map_zero,sub_zero]
  have hnorm := (1-w.2*T).le_opNorm u
  rw [hdef] at hnorm
  have hlt : ‖1-w.2*T‖ < 1 := sub_pos.mp h
  exact (lt_irrefl ‖u‖) (hnorm.trans_lt (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hu)))

/-- The same finite panel of rational real phases and inverse trials certifies
all pairs in a compact set. The certificate has one positive graph-norm
margin over the entire set. -/
theorem noFlatOn_compactPair_iff_finite_inverseTrials {X : Type*} [TopologicalSpace X]
    (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j))
    {K : Set (X × ℝ)} (hK : IsCompact K)
    (hell : ∀ p ∈ K, ∃ a > 0, RealElliptic (A p.1) a) :
    (∀ p ∈ K, ¬ Flat (A p.1) p.2) ↔
      ∃ W : Finset InverseTrial, ∃ g > 0, ∀ p ∈ K,
        ∃ w ∈ W, g ≤ inverseTrialMargin (A p.1) (hA p.1) p.2 w := by
  constructor
  · intro hnf
    apply exists_finite_positive_panel_on_compact hK
      (fun w p => inverseTrialMargin (A p.1) (hA p.1) p.2 w)
    · intro w
      have hleft : Continuous (fun p : X × ℝ => w.2*formPencil (A p.1) (hA p.1) p.2
          (normalizedRationalRealPhase w.1)) :=
        continuous_const.clm_comp (continuous_parametric_formPencil A hA hc _)
      have hsub : Continuous (fun p : X × ℝ => (1:GraphEnd)-w.2*formPencil (A p.1) (hA p.1) p.2
          (normalizedRationalRealPhase w.1)) := continuous_const.sub hleft
      exact continuous_const.sub ((@continuous_norm GraphEnd _).comp hsub)
    · intro p hp
      obtain ⟨a,ha,hap⟩ := hell p hp
      obtain ⟨q,hq⟩ := exists_rationalRealPhase_omission_of_not_flat (A p.1) (hA p.1) ha hap p.2 (hnf p hp)
      obtain ⟨T,hT⟩ := (isUnit_formPencil_iff_omitted (A p.1) (hA p.1) a ha hap p.2 _).mpr hq
      refine ⟨(q,↑T⁻¹),?_⟩
      simp only [inverseTrialMargin,← hT,← Units.val_mul,inv_mul_cancel,Units.val_one,sub_self]
      exact sub_pos.mpr ((@norm_zero GraphEnd _).trans_lt zero_lt_one)
  · rintro ⟨W,g,hg,hW⟩ p hp hflat
    obtain ⟨w,_,hw⟩ := hW p hp
    exact inverseTrialMargin_omits (A p.1) (hA p.1) p.2 w (hg.trans_le hw) (hflat _)

private theorem modeCube_subset_of_le {n m : ℕ} (h : n ≤ m) : modeCube n ⊆ modeCube m := by
  intro g hg
  simp only [modeCube,Fintype.mem_piFinset,Finset.mem_Icc] at hg ⊢
  intro i
  have h' : (n:ℤ) ≤ (m:ℤ) := by exact_mod_cast h
  exact ⟨(neg_le_neg h').trans (hg i).1,(hg i).2.trans h'⟩

/-- One exterior cube and one positive coercivity constant work at
every prescribed phase, every energy below the ceiling, and every
material with the given floor. -/
theorem exists_common_exteriorCube_uniform (Q : Finset RationalPhase)
    {a : ℝ} (ha : 0 < a) (Emax : ℝ) :
    ∃ (N : ℕ) (γ : ℝ), 0 < γ ∧
      ∀ q ∈ Q, ∀ (A : Field) (hA : BoundedField A), RealElliptic A a → ∀ E ≤ Emax,
        ComplexCoercive (H := exteriorGraph 0 (modeCube N))
          (fixedExteriorCompression A hA E (normalizedRationalRealPhase q) (modeCube N)) γ := by
  classical
  by_cases hQ : Q.Nonempty
  swap
  · exact ⟨0,1,zero_lt_one,fun q hq => (hQ ⟨q,hq⟩).elim⟩
  let w := max 0 ((Emax+a/2)/(a/2))
  have hw₀ : 0 ≤ w := le_max_left _ _
  have hw : Emax+a/2 ≤ (a/2)*w := by
    have h := (div_le_iff₀ (half_pos ha)).mp (le_max_right 0 ((Emax+a/2)/(a/2)))
    dsimp only [w]
    linarith only [h]
  choose J hJ using fun q : RationalPhase => exists_exterior_floor (normalizedRationalRealPhase q) w hw₀
  let d (q : RationalPhase) := fixedExteriorCoercivityFloor (normalizedRationalRealPhase q) (a/2)
  let γ := Q.inf' hQ d
  have hγ : 0 < γ := (Finset.lt_inf'_iff (f := d) hQ).2 fun q _ =>
    fixedExteriorCoercivityFloor_pos (normalizedRationalRealPhase q) (half_pos ha)
  refine ⟨Q.sup J,γ,hγ,fun q hq A hA hell E hE u => ?_⟩
  have hc : (J q) ≤ Q.sup J := Finset.le_sup hq
  have hfloor : ∀ n ∉ modeCube (Q.sup J), w ≤ modeWeight (normalizedRationalRealPhase q) n := by
    intro n hn
    exact hJ q n (fun h => hn (modeCube_subset_of_le hc h))
  have hEE : E+a/2 ≤ (a-a/2)*w := by
    rw [show a-a/2=a/2 by ring]
    exact (add_le_add hE le_rfl).trans hw
  have hco := fixedExteriorCompression_coercive_floor A hA (E := E) hell
    (normalizedRationalRealPhase q) (modeCube (Q.sup J)) hfloor (half_pos ha)
    (by linarith only [ha]) hEE
  exact (mul_le_mul_of_nonneg_right (Finset.inf'_le d hq) (sq_nonneg ‖u‖)).trans (hco u)

/-- One exterior cube works for every energy below the ceiling and every
phase in a finite prescribed panel, under a common positive material floor. -/
theorem exists_common_exteriorCube (Q : Finset RationalPhase) {a : ℝ} (ha : 0 < a) (Emax : ℝ) :
    ∃ N : ℕ, ∀ q ∈ Q, ∀ (A : Field) (hA : BoundedField A), RealElliptic A a → ∀ E ≤ Emax,
      ∃ d > 0, ComplexCoercive (H := exteriorGraph 0 (modeCube N))
        (fixedExteriorCompression A hA E (normalizedRationalRealPhase q) (modeCube N)) d := by
  obtain ⟨N,γ,hγ,hN⟩ := exists_common_exteriorCube_uniform Q ha Emax
  exact ⟨N,fun q hq A hA hFloor E hE => ⟨γ,hγ,hN q hq A hA hFloor E hE⟩⟩

def graphExterior (S : Finset Index) (T : GraphEnd) : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  (exteriorGraph 0 S).orthogonalProjectionOnto.comp (T.comp (exteriorGraph 0 S).subtypeL)

private def graphLow (S : Finset Index) (T : GraphEnd) : lowGraph 0 S →L[ℂ] lowGraph 0 S :=
  (lowGraph 0 S).orthogonalProjectionOnto.comp (T.comp (lowGraph 0 S).subtypeL)

private def graphUpper (S : Finset Index) (T : GraphEnd) : exteriorGraph 0 S →L[ℂ] lowGraph 0 S :=
  (lowGraph 0 S).orthogonalProjectionOnto.comp (T.comp (exteriorGraph 0 S).subtypeL)

private def graphLower (S : Finset Index) (T : GraphEnd) : lowGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  (exteriorGraph 0 S).orthogonalProjectionOnto.comp (T.comp (lowGraph 0 S).subtypeL)

/-- The finite effective operator obtained with a specified approximation
to the exterior inverse. -/
def graphSchurWithInverse (S : Finset Index) (T : GraphEnd)
    (D : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S) : lowGraph 0 S →L[ℂ] lowGraph 0 S :=
  graphLow S T - (graphUpper S T).comp (D.comp (graphLower S T))

def graphSchur (S : Finset Index) (T : GraphEnd) : lowGraph 0 S →L[ℂ] lowGraph 0 S :=
  graphSchurWithInverse S T (Ring.inverse (graphExterior S T))

private theorem continuous_graphExterior (S : Finset Index) : Continuous (graphExterior S) :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

private theorem continuous_graphSchurWithInverse (S : Finset Index) : Continuous
    (fun p : GraphEnd × (exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S) => graphSchurWithInverse S p.1 p.2) := by
  unfold graphSchurWithInverse graphLow graphUpper graphLower
  exact (continuous_const.clm_comp (continuous_fst.clm_comp continuous_const)).sub
    ((continuous_const.clm_comp (continuous_fst.clm_comp continuous_const)).clm_comp
      (continuous_snd.clm_comp (continuous_const.clm_comp (continuous_fst.clm_comp continuous_const))))

set_option maxHeartbeats 1400000 in
theorem continuous_graphSchur_of_unit {X : Type*} [TopologicalSpace X] {T : X → GraphEnd}
    (S : Finset Index) (hT : Continuous T) (hunit : ∀ x, IsUnit (graphExterior S (T x))) :
    Continuous (fun x => graphSchur S (T x)) := by
  have hinv : Continuous (fun x => Ring.inverse (graphExterior S (T x))) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h := NormedRing.inverse_continuousAt (R := exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S) (hunit x).unit
    rw [(hunit x).unit_spec] at h
    have hx : ContinuousAt (fun y : X => graphExterior S (T y)) x :=
      ((continuous_graphExterior S).comp hT).continuousAt
    exact ContinuousAt.comp' (f := fun y : X => graphExterior S (T y)) (x := x) h hx
  let F (x : X) : GraphEnd × (exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S) :=
    (T x,Ring.inverse (graphExterior S (T x)))
  have hF : Continuous F := hT.prodMk hinv
  let G (p : GraphEnd × (exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S)) := graphSchurWithInverse S p.1 p.2
  have hG : Continuous G := continuous_graphSchurWithInverse S
  have hs : (fun x => graphSchur S (T x)) = G ∘ F := rfl
  rw [hs]
  exact hG.comp hF

set_option maxHeartbeats 1800000 in
/-- The exact finite Schur determinant detects every nonzero weak kernel
when the exterior block is invertible. -/
theorem graphSchur_det_eq_zero_iff_kernel (S : Finset Index) (T : GraphEnd)
    (hunit : IsUnit (graphExterior S T)) :
    (graphSchur S T).det = 0 ↔ ∃ u, u ≠ 0 ∧ T u = 0 := by
  let L := formGraphSplit 0 S
  let D := ContinuousLinearEquiv.ofUnit hunit.unit
  have hD : D.toContinuousLinearMap = graphExterior S T := hunit.unit_spec
  have hInv : D.symm.toContinuousLinearMap = Ring.inverse (graphExterior S T) := by
    rw [← hunit.unit_spec,Ring.inverse_unit]
    rfl
  let Q := Schur.block (graphLow S T).toLinearMap (graphUpper S T).toLinearMap
    (graphLower S T).toLinearMap D.toLinearEquiv
  have hQ (v : lowGraph 0 S × exteriorGraph 0 S) : L.symm (T (L v)) = Q v := by
    have hDv : D v.2 = graphExterior S T v.2 := DFunLike.congr_fun hD v.2
    change L.symm (T (L v)) = (graphLow S T v.1+graphUpper S T v.2,graphLower S T v.1+D v.2)
    rw [hDv]
    apply Prod.ext <;> simp only [L,graphLow,graphUpper,graphLower,graphExterior,
      formGraphSplit_symm_fst,formGraphSplit_symm_snd,formGraphSplit_apply,ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply,map_add,Prod.fst_add,Prod.snd_add]
  have hS : (graphSchur S T).toLinearMap = Schur.complement (graphLow S T).toLinearMap
      (graphUpper S T).toLinearMap (graphLower S T).toLinearMap D.toLinearEquiv := by
    unfold graphSchur graphSchurWithInverse
    rw [← hInv]
    rfl
  change (graphSchur S T).toLinearMap.det = 0 ↔ _
  rw [hS,← Schur.exists_nonzero_solution_iff_det_eq_zero]
  constructor
  · rintro ⟨v,hv,hz⟩
    refine ⟨L v,fun h => hv (L.map_eq_zero_iff.mp h),L.symm.map_eq_zero_iff.mp ?_⟩
    exact (hQ v).trans hz
  · rintro ⟨u,hu,hz⟩
    refine ⟨L.symm u,fun hz => hu (L.symm.map_eq_zero_iff.mp hz),?_⟩
    rw [← hQ,L.apply_symm_apply,hz,map_zero]

/-- One Fourier cutoff and one coercivity floor suffice for all exterior
blocks in the exact determinant panel of a compact no-flat family. -/
theorem noFlatOn_compactPair_iff_finite_uniformSchurDeterminantPanel {X : Type*} [TopologicalSpace X]
    (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j))
    {K : Set (X × ℝ)} (hK : IsCompact K) {a : ℝ} (ha : 0 < a)
    (hell : ∀ p ∈ K, RealElliptic (A p.1) a) :
    (∀ p ∈ K, ¬ Flat (A p.1) p.2) ↔
      ∃ (N : ℕ) (Q : Finset RationalPhase) (γ g : ℝ), 0 < γ ∧ 0 < g ∧
        (∀ q ∈ Q, ∀ p ∈ K, ComplexCoercive (H := exteriorGraph 0 (modeCube N))
          (graphExterior (modeCube N)
            (formPencil (A p.1) (hA p.1) p.2 (normalizedRationalRealPhase q))) γ) ∧
        ∀ p ∈ K, ∃ q ∈ Q, g ≤ ‖(graphSchur (modeCube N)
          (formPencil (A p.1) (hA p.1) p.2 (normalizedRationalRealPhase q))).det‖ := by
  classical
  constructor
  · intro hnf
    obtain ⟨W,g₀,hg₀,hW⟩ := (noFlatOn_compactPair_iff_finite_inverseTrials A hA hc hK
      (fun p hp => ⟨a,ha,hell p hp⟩)).mp hnf
    let Q : Finset RationalPhase := W.image Prod.fst
    obtain ⟨Emax,hEmax⟩ := (hK.image continuous_snd).bddAbove
    obtain ⟨N,γ,hγ,hN⟩ := exists_common_exteriorCube_uniform Q ha Emax
    have hco (q : RationalPhase) (hq : q ∈ Q) (p : X × ℝ) (hp : p ∈ K) :
        ComplexCoercive (H := exteriorGraph 0 (modeCube N))
          (graphExterior (modeCube N)
            (formPencil (A p.1) (hA p.1) p.2 (normalizedRationalRealPhase q))) γ :=
      hN q hq (A p.1) (hA p.1) (hell p hp) p.2 (hEmax ⟨p,hp,rfl⟩)
    have hExt (q : RationalPhase) (hq : q ∈ Q) (p : X × ℝ) (hp : p ∈ K) :
        IsUnit (graphExterior (modeCube N) (formPencil (A p.1) (hA p.1) p.2 (normalizedRationalRealPhase q))) :=
      (hco q hq p hp).isUnit_operator hγ
    let T (q : Q) (p : K) := formPencil (A p.1.1) (hA p.1.1) p.1.2 (normalizedRationalRealPhase q.1)
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hcont (q : Q) : Continuous (fun p : K => ‖(graphSchur (modeCube N) (T q p)).det‖) :=
      ((ContinuousLinearMap.continuous_det (𝕜 := ℂ) (E := lowGraph 0 (modeCube N))).comp (continuous_graphSchur_of_unit _
        ((continuous_parametric_formPencil A hA hc _).comp continuous_subtype_val)
        (fun p : K => hExt q q.2 p p.2))).norm
    have hpos (p : K) (_ : p ∈ (univ : Set K)) : ∃ q : Q, 0 < ‖(graphSchur (modeCube N) (T q p)).det‖ := by
      obtain ⟨w,hw,hm⟩ := hW p p.2
      let q : Q := ⟨w.1,Finset.mem_image_of_mem Prod.fst hw⟩
      refine ⟨q,norm_pos_iff.mpr fun hz => ?_⟩
      exact inverseTrialMargin_omits (A p.1.1) (hA p.1.1) p.1.2 w (hg₀.trans_le hm)
        ((present_iff_formPencil_kernel _ _ _ _).mpr ((graphSchur_det_eq_zero_iff_kernel _ _
          (hExt q q.2 p p.2)).mp hz))
    obtain ⟨_,g,hg,hgQ⟩ := exists_finite_positive_panel_on_compact isCompact_univ _ hcont hpos
    refine ⟨N,Q,γ,g,hγ,hg,hco,?_⟩
    intro p hp
    obtain ⟨q,_,hq⟩ := hgQ ⟨p,hp⟩ (mem_univ _)
    exact ⟨q,q.2,hq⟩
  · rintro ⟨N,Q,γ,g,hγ,hg,hco,hPanel⟩ p hp hflat
    obtain ⟨q,hq,hgq⟩ := hPanel p hp
    have hn := (graphSchur_det_eq_zero_iff_kernel _ _ ((hco q hq p hp).isUnit_operator hγ)).mpr
      ((present_iff_formPencil_kernel _ _ _ _).mp (hflat (normalizedRationalRealPhase q)))
    rw [hn,norm_zero] at hgq
    exact hg.not_ge hgq

/-- A compact no-flat family admits a single Fourier cutoff and a finite
panel whose exact graph Schur determinants have common positive margin.
Conversely, such determinant margins certify the family. -/
theorem noFlatOn_compactPair_iff_finite_schurDeterminantPanel {X : Type*} [TopologicalSpace X]
    (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j))
    {K : Set (X × ℝ)} (hK : IsCompact K) {a : ℝ} (ha : 0 < a)
    (hell : ∀ p ∈ K, RealElliptic (A p.1) a) :
    (∀ p ∈ K, ¬ Flat (A p.1) p.2) ↔
      ∃ (N : ℕ) (Q : Finset RationalPhase) (g : ℝ), 0 < g ∧
        (∀ q ∈ Q, ∀ p ∈ K, IsUnit (graphExterior (modeCube N)
          (formPencil (A p.1) (hA p.1) p.2 (normalizedRationalRealPhase q)))) ∧
        ∀ p ∈ K, ∃ q ∈ Q, g ≤ ‖(graphSchur (modeCube N)
          (formPencil (A p.1) (hA p.1) p.2 (normalizedRationalRealPhase q))).det‖ := by
  constructor
  · intro hnf
    obtain ⟨N,Q,γ,g,hγ,hg,hco,hPanel⟩ :=
      (noFlatOn_compactPair_iff_finite_uniformSchurDeterminantPanel A hA hc hK ha hell).mp hnf
    exact ⟨N,Q,g,hg,fun q hq p hp => (hco q hq p hp).isUnit_operator hγ,hPanel⟩
  · rintro ⟨N,Q,g,hg,hExt,hPanel⟩ p hp hflat
    obtain ⟨q,hq,hgq⟩ := hPanel p hp
    have hn := (graphSchur_det_eq_zero_iff_kernel _ _ (hExt q hq p hp)).mpr
      ((present_iff_formPencil_kernel _ _ _ _).mp (hflat (normalizedRationalRealPhase q)))
    rw [hn,norm_zero] at hgq
    exact hg.not_ge hgq

end Class43

namespace FourierArrayFamily

set_option maxHeartbeats 1400000 in
/-- The multiplication operator by each coefficient entry depends continuously
on the array parameters in operator norm. -/
theorem tensor_entry_continuous {ι : Type*} [Fintype ι] (F : FourierArrayFamily ι) (i j : Fin 3) :
    Continuous (fun v : ι → ℝ => fieldEntryCLM (F.tensor v).field (F.tensor v).boundedField i j) := by
  let C := (constantTensor F.background F.backgroundSymmetric).field
  let B (l : ι) := (F.basisTensor l).field
  have hC : C = fun _ => F.background := by
    funext x i j
    exact constantTensor_field _ _ _ _ _
  have hF (v : ι → ℝ) : (F.tensor v).field = coefficientField C B v := by rw [F.tensor_field,hC]
  convert continuous_coefficientField_entry C B (constantTensor F.background F.backgroundSymmetric).boundedField
    (fun l => (F.basisTensor l).boundedField) i j using 1
  funext v
  simp only [hF]

set_option maxHeartbeats 1400000 in
/-- Actual coefficient arrays with one fixed finite Fourier support satisfy
the operator-norm continuity needed by the compact phase panel. -/
theorem compactPair_iff_finite_inverseTrials {ι : Type*} [Fintype ι] (F : FourierArrayFamily ι)
    {K : Set ((ι → ℝ) × ℝ)} (hK : IsCompact K) {a : ℝ} (ha : 0 < a)
    (hell : ∀ p ∈ K, RealElliptic (F.tensor p.1).field a) :
    (∀ p ∈ K, ¬ Flat (F.tensor p.1).field p.2) ↔
      ∃ W : Finset Class43.InverseTrial, ∃ g > 0, ∀ p ∈ K, ∃ w ∈ W,
        g ≤ Class43.inverseTrialMargin (F.tensor p.1).field (F.tensor p.1).boundedField p.2 w := by
  let A (v : ι → ℝ) := (F.tensor v).field
  let hA (v : ι → ℝ) : BoundedField (A v) := (F.tensor v).boundedField
  exact Class43.noFlatOn_compactPair_iff_finite_inverseTrials A hA (tensor_entry_continuous F) hK
    (fun p hp => ⟨a,ha,hell p hp⟩)

set_option maxHeartbeats 1400000 in
/-- A common cube and rational phase panel with a strict finite determinant
margin characterize no flat energy for compact finite-Fourier arrays. -/
theorem compactPair_iff_finite_schurDeterminantPanel {ι : Type*} [Fintype ι] (F : FourierArrayFamily ι)
    {K : Set ((ι → ℝ) × ℝ)} (hK : IsCompact K) {a : ℝ} (ha : 0 < a)
    (hell : ∀ p ∈ K, RealElliptic (F.tensor p.1).field a) :
    (∀ p ∈ K, ¬ Flat (F.tensor p.1).field p.2) ↔
      ∃ (N : ℕ) (Q : Finset Class43.RationalPhase) (g : ℝ), 0 < g ∧
        (∀ q ∈ Q, ∀ p ∈ K, IsUnit (Class43.graphExterior (modeCube N)
          (formPencil (F.tensor p.1).field (F.tensor p.1).boundedField p.2 (normalizedRationalRealPhase q)))) ∧
        ∀ p ∈ K, ∃ q ∈ Q, g ≤ ‖(Class43.graphSchur (modeCube N)
          (formPencil (F.tensor p.1).field (F.tensor p.1).boundedField p.2 (normalizedRationalRealPhase q))).det‖ := by
  let A (v : ι → ℝ) := (F.tensor v).field
  let hA (v : ι → ℝ) : BoundedField (A v) := (F.tensor v).boundedField
  exact Class43.noFlatOn_compactPair_iff_finite_schurDeterminantPanel A hA (tensor_entry_continuous F) hK ha hell

set_option maxHeartbeats 1400000 in
/-- Compact finite-Fourier coefficient arrays admit the exact determinant
panel with a common exterior coercivity floor. -/
theorem compactPair_iff_finite_uniformSchurDeterminantPanel {ι : Type*} [Fintype ι]
    (F : FourierArrayFamily ι) {K : Set ((ι → ℝ) × ℝ)} (hK : IsCompact K)
    {a : ℝ} (ha : 0 < a) (hell : ∀ p ∈ K, RealElliptic (F.tensor p.1).field a) :
    (∀ p ∈ K, ¬ Flat (F.tensor p.1).field p.2) ↔
      ∃ (N : ℕ) (Q : Finset Class43.RationalPhase) (γ g : ℝ), 0 < γ ∧ 0 < g ∧
        (∀ q ∈ Q, ∀ p ∈ K, ComplexCoercive (H := exteriorGraph 0 (modeCube N))
          (Class43.graphExterior (modeCube N)
            (formPencil (F.tensor p.1).field (F.tensor p.1).boundedField p.2
              (normalizedRationalRealPhase q))) γ) ∧
        ∀ p ∈ K, ∃ q ∈ Q, g ≤ ‖(Class43.graphSchur (modeCube N)
          (formPencil (F.tensor p.1).field (F.tensor p.1).boundedField p.2
            (normalizedRationalRealPhase q))).det‖ := by
  let A (v : ι → ℝ) := (F.tensor v).field
  let hA (v : ι → ℝ) : BoundedField (A v) := (F.tensor v).boundedField
  exact Class43.noFlatOn_compactPair_iff_finite_uniformSchurDeterminantPanel
    A hA (tensor_entry_continuous F) hK ha hell

end FourierArrayFamily

end PeriodicAcoustic
