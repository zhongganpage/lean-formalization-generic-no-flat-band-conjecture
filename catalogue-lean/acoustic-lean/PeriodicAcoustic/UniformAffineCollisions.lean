import PeriodicAcoustic.ParametricCollisionResultant
import PeriodicAcoustic.AxialGenericityUnconditional
import PeriodicAcoustic.ConstantIncrementGenericity
import PeriodicAcoustic.CompactAdjustmentPanel

/-! Uniform counts for collision amplitudes in compact norm-continuous
families of physical coefficient multipliers. -/

noncomputable section

open Set Filter Module
open scoped Topology ENat InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private abbrev GraphOperator := formGraph 0 →L[ℂ] formGraph 0

private theorem formPencil_affine_split (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) (s E : ℝ) :
    formPencil (affineField A B s) (affineField_bounded _ _ hA hB s) E k =
      formPencil A hA E k + (s : ℂ) • formPencil B hB 0 k := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [add_apply,smul_apply,inner_add_right,inner_smul_right,
    inner_formPencil_physical,inner_formPencil_physical,inner_formPencil_physical,
    affineField_weakForm A B hA hB]
  push_cast
  ring

private def ambientAffineResolvent {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (H : Z →L[ℂ] GraphOperator) (P : GraphOperator) (p : Z × ℂ) : CellL2 →L[ℂ] CellL2 :=
  (formGraphValue 0).comp ((Ring.inverse (H p.1 + p.2 • P)).comp (formGraphValue 0).adjoint)

private theorem analyticAt_ambientAffineResolvent {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (H : Z →L[ℂ] GraphOperator) (P : GraphOperator) (p : Z × ℂ) (h : IsUnit (H p.1 + p.2 • P)) :
    AnalyticAt ℂ (ambientAffineResolvent H P) p := by
  have hP : AnalyticAt ℂ (fun q : Z × ℂ => H q.1 + q.2 • P) p := by
    have ha' : AnalyticAt ℂ (H : Z → GraphOperator) p.1 :=
      ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := Z) (F := GraphOperator) H p.1
    have ha : AnalyticAt ℂ (fun q : Z × ℂ => H q.1) p :=
      ha'.comp (f := Prod.fst) ((ContinuousLinearMap.fst ℂ Z ℂ).analyticAt p)
    let M : ℂ →L[ℂ] GraphOperator := (ContinuousLinearMap.id ℂ ℂ).smulRight P
    have hM : AnalyticAt ℂ (M : ℂ → GraphOperator) p.2 :=
      ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ) (F := GraphOperator) M p.2
    exact ha.add (hM.comp (f := Prod.snd) ((ContinuousLinearMap.snd ℂ Z ℂ).analyticAt p))
  have hR := ((analyticOnNhd_inverse (𝕜 := ℂ) (A := GraphOperator)) _ h).comp
    (f := fun q : Z × ℂ => H q.1 + q.2 • P) hP
  exact Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex hR analyticAt_const)

private theorem reference_isUnit (A : Field) (hA : BoundedField A) (k : Phase)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) : IsUnit (formPencil A hA (-1) k) :=
  (isUnit_formPencil_iff_omitted A hA a ha hell (-1) k).mpr fun hp =>
    (by norm_num : ¬ 0 ≤ (-1 : ℝ)) (present_nonneg ha.le hA hell hp)

set_option maxHeartbeats 700000 in
/-- The arbitrary-list cardinality assertion on compact norm-continuous
families. The only input about the adjustment is countability of common
energies along each path and ellipticity on a neighborhood of the window. -/
theorem uniform_affine_collision_count_on_compact {X : Type*} [TopologicalSpace X]
    (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hAs : ∀ x y i j, A x y i j = A x y j i)
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j))
    (B : Field) (hB : BoundedField B) (hBs : ∀ y i j, B y i j = B y j i) (k l : Phase)
    (K : Set X) (hK : IsCompact K) (J I : Set ℝ) (hJ : IsCompact J) (hI : IsCompact I)
    (hell : ∀ x ∈ K, ∀ s ∈ J,
      ∀ᶠ t in 𝓝 s, ∃ a > 0, RealElliptic (affineField (A x) B t) a)
    (hcount : ∀ x ∈ K, {t | (∃ a > 0, RealElliptic (affineField (A x) B t) a) ∧
      ∃ E, Present (affineField (A x) B t) k E ∧ Present (affineField (A x) B t) l E}.Countable) :
    ∃ N : ℕ, ∀ x ∈ K,
      {s ∈ J | ∃ E ∈ I, Present (affineField (A x) B s) k E ∧
        Present (affineField (A x) B s) l E}.encard ≤ N := by
  let base (x : X) : GraphOperator × GraphOperator := (formPencil (A x) (hA x) (-1) k,formPencil (A x) (hA x) (-1) l)
  have hbase (j : Phase) (E : ℝ) : Continuous (fun x => formPencil (A x) (hA x) E j) := by
    unfold formPencil
    refine Continuous.sub (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ => ?_) continuous_const
    exact continuous_const.clm_comp ((hc i l).clm_comp continuous_const)
  have hb : Continuous base := (hbase k (-1)).prodMk (hbase l (-1))
  let F (x : X) (t : ℝ) := affineField (A x) B t
  have hF (x : X) (t : ℝ) : BoundedField (F x t) := affineField_bounded _ _ (hA x) hB t
  have hSym (x : X) (t : ℝ) (y : Cell) (i j : Fin 3) : F x t y i j = F x t y j i := by
    simp only [F,affineField,hAs x y i j,hBs y i j]
  let P (j : Phase) (p : X × (ℝ × ℝ)) := formPencil (F p.1 p.2.1) (hF p.1 p.2.1) p.2.2 j
  have hP (j : Phase) : Continuous (P j) := by
    have hEq (p : X × (ℝ × ℝ)) : P j p = formPencil (A p.1) (hA p.1) p.2.2 j +
        (p.2.1 : ℂ) • formPencil B hB 0 j := formPencil_affine_split _ _ _ _ _ _ _
    rw [funext hEq]
    have hp₀ : Continuous (fun p : X × (ℝ × ℝ) => (p.1,p.2.2)) := by fun_prop
    have hp₁ : Continuous (fun p : X × (ℝ × ℝ) => (p.2.1 : ℂ)) := by fun_prop
    exact ((continuous_parametric_formPencil A hA hc j).comp hp₀).add (hp₁.smul continuous_const)
  let S := (K ×ˢ (J ×ˢ I)) ∩ {p | ¬ IsUnit (P k p) ∧ ¬ IsUnit (P l p)}
  have hunit : IsOpen {T : GraphOperator | IsUnit T} := Units.isOpen (R := GraphOperator)
  have hS : IsCompact S := (hK.prod (hJ.prod hI)).inter_right
    ((hunit.preimage (hP k)).isClosed_compl.inter (hunit.preimage (hP l)).isClosed_compl)
  have hSphys (p : X × (ℝ × ℝ)) (hp : p ∈ K ×ˢ (J ×ˢ I)) :
      p ∈ S ↔ Present (F p.1 p.2.1) k p.2.2 ∧ Present (F p.1 p.2.1) l p.2.2 := by
    obtain ⟨a,ha,hell'⟩ := (hell _ hp.1 _ hp.2.1).self_of_nhds
    have hi (j : Phase) : ¬ IsUnit (P j p) ↔ Present (F p.1 p.2.1) j p.2.2 := by
      change ¬ IsUnit (formPencil (F p.1 p.2.1) (hF p.1 p.2.1) p.2.2 j) ↔ _
      rw [isUnit_formPencil_iff_omitted _ _ a ha hell',not_not]
    exact ⟨fun h => ⟨(hi k).mp h.2.1,(hi l).mp h.2.2⟩,fun h => ⟨hp,(hi k).mpr h.1,(hi l).mpr h.2⟩⟩
  let T := ambientAffineResolvent (Z := GraphOperator × GraphOperator)
    (ContinuousLinearMap.fst ℂ GraphOperator GraphOperator) (formPencil B hB 0 k)
  let U := ambientAffineResolvent (Z := GraphOperator × GraphOperator)
    (ContinuousLinearMap.snd ℂ GraphOperator GraphOperator) (formPencil B hB 0 l)
  have hT (x : X) (t : ℝ) {a : ℝ} (ha : 0 < a) (he : RealElliptic (F x t) a) :
      T (base x,(t : ℂ)) = fibreResolvent (F x t) (hF x t) a ha he k := by
    unfold T ambientAffineResolvent fibreResolvent
    rw [referenceFibreInverse_eq_ringInverse,show formPencil (F x t) (hF x t) (-1) k =
      formPencil (A x) (hA x) (-1) k + (t : ℂ) • formPencil B hB 0 k from
        formPencil_affine_split (A x) B (hA x) hB k t (-1)]
    rfl
  have hU (x : X) (t : ℝ) {a : ℝ} (ha : 0 < a) (he : RealElliptic (F x t) a) :
      U (base x,(t : ℂ)) = fibreResolvent (F x t) (hF x t) a ha he l := by
    unfold U ambientAffineResolvent fibreResolvent
    rw [referenceFibreInverse_eq_ringInverse,show formPencil (F x t) (hF x t) (-1) l =
      formPencil (A x) (hA x) (-1) l + (t : ℂ) • formPencil B hB 0 l from
        formPencil_affine_split (A x) B (hA x) hB l t (-1)]
    rfl
  have hlocal (p : X × (ℝ × ℝ)) (hp : p ∈ S) : ∃ D : (GraphOperator × GraphOperator) × ℝ → ℂ,
      AnalyticAt ℝ D (base p.1,p.2.1) ∧
      (∀ᶠ q in 𝓝 p, q ∈ S → D (base q.1,q.2.1) = 0) ∧
      ¬ ∀ᶠ t in 𝓝 p.2.1, D (base p.1,t) = 0 := by
    obtain ⟨a,ha,he⟩ := (hell _ hp.1.1 _ hp.1.2.1).self_of_nhds
    have hE : 0 ≤ p.2.2 := present_nonneg ha.le (hF _ _) he ((hSphys p hp.1).mp hp).1
    let μ := ((p.2.2 : ℂ)+1)⁻¹
    have hE₀ : (p.2.2 : ℂ)+1 ≠ 0 := by exact_mod_cast (show p.2.2+1 ≠ 0 by linarith)
    have hμ : μ ≠ 0 := inv_ne_zero hE₀
    have haT : AnalyticAt ℂ T (base p.1,(p.2.1 : ℂ)) := by
      apply analyticAt_ambientAffineResolvent
      change IsUnit (formPencil (A p.1) (hA p.1) (-1) k + (p.2.1 : ℂ) • formPencil B hB 0 k)
      rw [← formPencil_affine_split (A p.1) B (hA p.1) hB k p.2.1 (-1)]
      exact reference_isUnit _ _ k ha he
    have haU : AnalyticAt ℂ U (base p.1,(p.2.1 : ℂ)) := by
      apply analyticAt_ambientAffineResolvent
      change IsUnit (formPencil (A p.1) (hA p.1) (-1) l + (p.2.1 : ℂ) • formPencil B hB 0 l)
      rw [← formPencil_affine_split (A p.1) B (hA p.1) hB l p.2.1 (-1)]
      exact reference_isUnit _ _ l ha he
    obtain ⟨D,hD,hzero,hroot⟩ := exists_parametric_collision_resultant T U (base p.1) p.2.1 μ hμ haT haU
      (by rw [hT _ _ ha he]; exact isCompactOperator_fibreResolvent _ _ _ _ _ _)
      (by rw [hU _ _ ha he]; exact isCompactOperator_fibreResolvent _ _ _ _ _ _)
      (by rw [hT _ _ ha he]; exact fibreResolvent_isSelfAdjoint _ _ (hSym _ _) _ _ _ _)
      (by rw [hU _ _ ha he]; exact fibreResolvent_isSelfAdjoint _ _ (hSym _ _) _ _ _ _)
    refine ⟨D,hD,?_,?_⟩
    · let g (q : X × (ℝ × ℝ)) := ((base q.1,q.2.1),((q.2.2 : ℂ)+1)⁻¹)
      have hga : Continuous (fun q : X × (ℝ × ℝ) => (base q.1,q.2.1)) :=
        (hb.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
      have hgb : Continuous (fun q : X × (ℝ × ℝ) => (q.2.2 : ℂ)+1) := by fun_prop
      have hg : ContinuousAt g p := hga.continuousAt.prodMk (hgb.continuousAt.inv₀ hE₀)
      filter_upwards [hg.tendsto.eventually hzero] with q h
      intro hq
      obtain ⟨b,hb',hf'⟩ := (hell _ hq.1.1 _ hq.1.2.1).self_of_nhds
      have hp' := (hSphys q hq.1).mp hq
      have hn' : 0 ≤ q.2.2 := present_nonneg hb'.le (hF _ _) hf' hp'.1
      have hz' : (q.2.2 : ℂ)+1 ≠ 0 := by exact_mod_cast (show q.2.2+1 ≠ 0 by linarith)
      apply h
      · change End.HasEigenvalue (T (base q.1,(q.2.1 : ℂ))).toLinearMap (((q.2.2 : ℂ)+1)⁻¹)
        rw [hT _ _ hb' hf']
        exact (present_iff_fibreResolvent_eigenvalue _ _ _ hb' hf' _ _ hz').mp hp'.1
      · change End.HasEigenvalue (U (base q.1,(q.2.1 : ℂ))).toLinearMap (((q.2.2 : ℂ)+1)⁻¹)
        rw [hU _ _ hb' hf']
        exact (present_iff_fibreResolvent_eigenvalue _ _ _ hb' hf' _ _ hz').mp hp'.2
    · intro hbad
      have hx' : ContinuousAt (fun t : ℝ => (base p.1,t)) p.2.1 := continuousAt_const.prodMk continuousAt_id
      have hpersist : ∀ᶠ t in 𝓝 p.2.1, (∃ a > 0, RealElliptic (F p.1 t) a) ∧
          ∃ E, Present (F p.1 t) k E ∧ Present (F p.1 t) l E := by
        filter_upwards [hx'.tendsto.eventually hroot,hbad,hell _ hp.1.1 _ hp.1.2.1] with t hr hz ht
        obtain ⟨b,hb',hf'⟩ := ht
        obtain ⟨ν,hν,hν₀,hν₁⟩ := hr hz
        change End.HasEigenvalue (T (base p.1,(t : ℂ))).toLinearMap ν at hν₀
        change End.HasEigenvalue (U (base p.1,(t : ℂ))).toLinearMap ν at hν₁
        rw [hT _ _ hb' hf'] at hν₀
        rw [hU _ _ hb' hf'] at hν₁
        have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          (fibreResolvent_isSelfAdjoint (F p.1 t) (hF p.1 t) (hSym p.1 t) b hb' hf' k)
        have hreal : (ν.re : ℂ) = ν := Complex.conj_eq_iff_re.mp (hsa.conj_eigenvalue_eq_self hν₀)
        let E := ν⁻¹.re - 1
        have hE : (E : ℂ)+1 = ν⁻¹ := by
          have he : ((ν⁻¹.re : ℝ) : ℂ) = ν⁻¹ := by rw [← hreal]; simp
          simpa [E] using he
        have hE' : (E : ℂ)+1 ≠ 0 := hE ▸ inv_ne_zero hν
        refine ⟨⟨b,hb',hf'⟩,E,?_,?_⟩
        · apply (present_iff_fibreResolvent_eigenvalue (F p.1 t) (hF p.1 t) b hb' hf' k E hE').mpr
          rwa [hE,inv_inv]
        · apply (present_iff_fibreResolvent_eigenvalue (F p.1 t) (hF p.1 t) b hb' hf' l E hE').mpr
          rwa [hE,inv_inv]
      obtain ⟨b,c,hbc,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hpersist
      exact (not_le_of_gt (hbc.1.trans hbc.2))
        (Cardinal.Real.Ioo_countable_iff.mp ((hcount _ hp.1.1).mono hsub))
  obtain ⟨N,hN⟩ := uniform_collision_projection_encard_le_of_analytic base hb S hS hlocal
  refine ⟨N,fun x hx => ?_⟩
  have hsub : {s ∈ J | ∃ E ∈ I, Present (F x s) k E ∧ Present (F x s) l E} ⊆
      {s | ∃ E, (x,s,E) ∈ S} := by
    rintro s ⟨hs,E,hE,hk,hl⟩
    exact ⟨E,(hSphys (x,s,E) ⟨hx,hs,hE⟩).mpr ⟨hk,hl⟩⟩
  exact (encard_mono hsub).trans (hN x)

/-- On any fixed compact admissible interval, a single cardinal bound works
for every base tensor in a norm-continuous compact family. Every list larger
than this bound has positive clearance on the whole family, with the chosen
member allowed to depend on the base tensor. -/
theorem uniform_axial_collision_count_and_clearance {X : Type*} [TopologicalSpace X]
    (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hAs : ∀ x y i j, A x y i j = A x y j i)
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j)) (j : Fin 3)
    (K : Set X) (hK : IsCompact K) (J I : Set ℝ) (hJ : IsCompact J) (hI : IsCompact I)
    (hell : ∀ x ∈ K, J ⊆ axialAdjustmentDomain (A x) j) :
    ∃ N : ℕ, (∀ x ∈ K, {s ∈ J | ∃ E ∈ I,
      Present (affineField (A x) (axialStiffnessField j) s) 0 E ∧
        Present (affineField (A x) (axialStiffnessField j) s) (axialComparisonPhase j) E}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card → ∃ r > 0, ∀ x ∈ K, ∃ s ∈ F,
        TwoPhaseWindowClearance (affineField (A x) (axialStiffnessField j) s) 0 (axialComparisonPhase j) I r := by
  let B := axialStiffnessField j
  let l := axialComparisonPhase j
  obtain ⟨N,hN⟩ := uniform_affine_collision_count_on_compact A hA hAs hc B
    (axialStiffnessField_bounded j) (axialStiffnessField_symmetric j) 0 l K hK J I hJ hI
    (fun x hx s hs => (axialAdjustmentDomain_isOpen (A x) j).mem_nhds (hell x hx hs))
    (fun x _ => axialAdjustment_collisions_countable (A x) (hA x) (hAs x) j)
  refine ⟨N,hN,fun F hF hcard => ?_⟩
  have hs (x : X) (hx : x ∈ K) : ∃ s ∈ (↑F : Set ℝ),
      (∃ a > 0, RealElliptic (affineField (A x) B s) a) ∧
      ∀ E ∈ I, ¬ (Present (affineField (A x) B s) 0 E ∧ Present (affineField (A x) B s) l E) := by
    let bad := {s ∈ J | ∃ E ∈ I, Present (affineField (A x) B s) 0 E ∧ Present (affineField (A x) B s) l E}
    have hn : ¬ (↑F : Set ℝ) ⊆ bad := by
      intro hsub
      have hf := (encard_mono hsub).trans (hN x hx)
      exact (not_le_of_gt hcard) (by exact_mod_cast (show (F.card : ℕ∞) ≤ (N : ℕ∞) by simpa using hf))
    obtain ⟨s,hs',hgood⟩ := not_subset.mp hn
    exact ⟨s,hs',hell x hx (hF hs'),fun E he hp => hgood ⟨hF hs',E,he,hp⟩⟩
  obtain ⟨G,hG,r,hr,h⟩ := exists_compact_twoPhase_adjustment_panel A hA hc B (axialStiffnessField_bounded j)
    0 l K hK I hI (↑F : Set ℝ) hs
  refine ⟨r,hr,fun x hx => ?_⟩
  obtain ⟨s,hs',hc'⟩ := h x hx
  exact ⟨s,hG hs',hc'⟩

end PeriodicAcoustic
