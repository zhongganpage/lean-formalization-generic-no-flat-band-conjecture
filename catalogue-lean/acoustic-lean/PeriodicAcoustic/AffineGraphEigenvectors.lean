import PeriodicAcoustic.PhysicalAffineCluster

/-! Local approximation of normalized physical fibre eigenvectors in the full
form norm at arbitrary multiplicity. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic

/-- Recover a graph vector from its physical value by the shifted resolvent. -/
def affineEigenGraphLift (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) (p : ℝ × ℝ) : CellL2 →L[ℂ] formGraph k :=
  ((p.2 : ℂ)+1) • (formGraphShift 0 k).toContinuousLinearMap.comp
    ((Ring.inverse (complexAffineGraphPencil A B hA hB (-1) k (p.1 : ℂ))).comp (formGraphValue 0).adjoint)

theorem continuousAt_affineEigenGraphLift (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) (s E : ℝ) {a : ℝ} (ha : 0 < a) (hell : RealElliptic (affineField A B s) a) :
    ContinuousAt (affineEigenGraphLift A B hA hB k) (s,E) := by
  let T := complexAffineGraphPencil A B hA hB (-1) k
  have hu : IsUnit (T (s : ℂ)) := by
    change IsUnit (complexAffineGraphPencil A B hA hB (-1) k (s : ℂ))
    rw [complexAffineGraphPencil_real]
    apply (isUnit_formPencil_iff_omitted _ _ a ha hell _ _).mpr
    exact fun h => (by norm_num : ¬ 0 ≤ (-1 : ℝ)) (present_nonneg ha.le (affineField_bounded _ _ hA hB s) hell h)
  have hI : AnalyticAt ℂ (fun z => Ring.inverse (T z)) (s : ℂ) :=
    ((analyticOnNhd_inverse (𝕜 := ℂ) (A := formGraph 0 →L[ℂ] formGraph 0)) _ hu).comp
      (f := T) (analyticAt_complexAffineGraphPencil A B hA hB (-1) k (s : ℂ))
  have hz : ContinuousAt (fun p : ℝ × ℝ => (p.1 : ℂ)) (s,E) :=
    Complex.continuous_ofReal.continuousAt.comp continuousAt_fst
  have hI' : ContinuousAt (fun z : ℂ => Ring.inverse (T z)) (s : ℂ) := hI.continuousAt
  have hi : ContinuousAt (fun p : ℝ × ℝ => Ring.inverse (T (p.1 : ℂ))) (s,E) :=
    ContinuousAt.comp (g := fun z : ℂ => Ring.inverse (T z)) (f := fun p : ℝ × ℝ => (p.1 : ℂ)) hI' hz
  exact ((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).add continuousAt_const).smul
    (continuousAt_const.clm_comp (hi.clm_comp continuousAt_const))

private theorem graphLift_eigensolution (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) (p : ℝ × ℝ) {a : ℝ} (ha : 0 < a) (hell : RealElliptic (affineField A B p.1) a)
    (he : (p.2 : ℂ)+1 ≠ 0) (x : CellL2)
    (hx : complexAffineResolvent A B hA hB k (p.1 : ℂ) x = ((p.2 : ℂ)+1)⁻¹ • x) :
    let u := affineEigenGraphLift A B hA hB k p x
    formGraphValue k u = x ∧
      ∀ w : FormVector k, weakForm (affineField A B p.1) w (formGraphEquiv k u) =
        (p.2 : ℂ)*inner ℂ w.val (formGraphValue k u) := by
  let u := affineEigenGraphLift A B hA hB k p x
  have hv : formGraphValue k u = x := calc
    _ = ((p.2 : ℂ)+1) • complexAffineResolvent A B hA hB k (p.1 : ℂ) x := by
      change formGraphValue k (((p.2 : ℂ)+1) • formGraphShift 0 k
        ((Ring.inverse (complexAffineGraphPencil A B hA hB (-1) k (p.1 : ℂ))) ((formGraphValue 0).adjoint x))) = _
      rw [map_smul,formGraphValue_shift]
      rfl
    _ = x := by rw [hx, smul_inv_smul₀ he]
  refine ⟨hv,?_⟩
  let F := affineField A B p.1
  let hF := affineField_bounded A B hA hB p.1
  let R := fibreResolvent F hF a ha hell k
  rw [complexAffineResolvent_real A B hA hB k p.1 ha hell] at hx
  have hgraph : (x, (p.2 : ℂ) • x) ∈ (realFibreOperator F hF a ha hell k).graph := by
    apply (mem_shiftedInversePMap_graph R _ _ _).mpr
    refine ⟨((p.2 : ℂ)+1) • x, ?_, ?_⟩
    · rw [map_smul, show R x = _ from hx, smul_inv_smul₀ he]
    · rw [add_smul, one_smul, add_sub_cancel_right]
  obtain ⟨v,hv',hw⟩ := (realFibreOperator_mem_graph_iff_weak F hF a ha hell k _ _).mp hgraph
  have eqv : formGraphEquiv k u = v := FormVector.val_injective k (hv.trans hv'.symm)
  intro w
  change weakForm F w (formGraphEquiv k u) = (p.2 : ℂ) * inner ℂ w.val (formGraphValue k u)
  rw [eqv, hw, inner_smul_right, hv]

private theorem linmap_pair_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (G H : X →L[ℂ] Y) (x y : X) (hx : ‖x‖ = 1) :
    ‖G x - H y‖ ≤ ‖G-H‖ + ‖H‖*‖x-y‖ := by
  calc _ = ‖(G-H) x + H (x-y)‖ := by rw [sub_apply, map_sub]; congr 1; abel
       _ ≤ ‖(G-H) x‖ + ‖H (x-y)‖ := norm_add_le _ _
       _ ≤ _ := by simpa only [hx, mul_one] using add_le_add ((G-H).le_opNorm x) (H.le_opNorm (x-y))

private theorem eventually_norm_op_sub_lt {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [TopologicalSpace Z] (G : Z → X →L[ℂ] Y)
    (z : Z) (hg : ContinuousAt G z) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 z, ‖G p - G z‖ < ε := by
  simpa only [dist_eq_norm] using ((Metric.tendsto_nhds (u := G) (a := G z)).mp hg.tendsto ε hε)

/-- At every nonnegative centre energy of a symmetric elliptic affine fibre,
nearby physical eigenvectors can be matched in graph norm with central
eigenvectors, both of unit physical mass. -/
theorem affine_normalized_weak_eigenvectors_graph_close (A B : Field) (hA : BoundedField A)
    (hB : BoundedField B) (k : Phase) (s E : ℝ) (hE : 0 ≤ E) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (affineField A B s) a) (hsym : ∀ x i j, affineField A B s x i j = affineField A B s x j i)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), ∀ b > 0, RealElliptic (affineField A B p.1) b →
      Present (affineField A B p.1) k p.2 → ∃ u v : formGraph k,
      ‖formGraphValue k u‖ = 1 ∧ ‖formGraphValue k v‖ = 1 ∧
      (∀ w : FormVector k, weakForm (affineField A B p.1) w (formGraphEquiv k u) =
        (p.2 : ℂ)*inner ℂ w.val (formGraphValue k u)) ∧
      (∀ w : FormVector k, weakForm (affineField A B s) w (formGraphEquiv k v) =
        (E : ℂ)*inner ℂ w.val (formGraphValue k v)) ∧ ‖u-v‖ < ε := by
  let T := complexAffineResolvent A B hA hB k
  let G := affineEigenGraphLift A B hA hB k
  have he : (E : ℂ)+1 ≠ 0 := by exact_mod_cast (show E+1 ≠ 0 by linarith)
  have hphys := complexAffineResolvent_real A B hA hB k s ha hell
  have hc : IsCompactOperator (T (s : ℂ)) := by
    change IsCompactOperator (complexAffineResolvent A B hA hB k (s : ℂ))
    rw [hphys]; exact isCompactOperator_fibreResolvent _ _ _ _ _ _
  have hs : IsSelfAdjoint (T (s : ℂ)) := by
    change IsSelfAdjoint (complexAffineResolvent A B hA hB k (s : ℂ))
    rw [hphys]; exact fibreResolvent_isSelfAdjoint _ _ hsym _ _ _ _
  obtain ⟨_,_,_,_,_,_,hclose⟩ := exists_matrix_cluster_with_close_eigenvectors T (s : ℂ) ((E : ℂ)+1)⁻¹
    (inv_ne_zero he) (analyticAt_complexAffineResolvent A B hA hB k s ha hell) hc hs
  let f (p : ℝ × ℝ) : ℂ × ℂ := ((p.1 : ℂ), ((p.2 : ℂ)+1)⁻¹)
  have hf : ContinuousAt f (s,E) := (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).prodMk
    (((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).add continuousAt_const).inv₀ he)
  let δ := ε / (2*(‖G (s,E)‖+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hg : ContinuousAt G (s,E) := continuousAt_affineEigenGraphLift A B hA hB k s E ha hell
  have hnear := eventually_norm_op_sub_lt G (s,E) hg (ε/2) (half_pos hε)
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), -1 < p.2 := continuousAt_snd.tendsto.eventually
    (lt_mem_nhds (show (-1 : ℝ) < E by linarith))
  filter_upwards [hf.tendsto.eventually (hclose δ hd), hnear, hpos] with p hp hg' hgt
  intro b hb ht hpres
  have he' : (p.2 : ℂ) + 1 ≠ 0 := by exact_mod_cast (show p.2 + 1 ≠ 0 by linarith)
  obtain ⟨x₀,hx₀,hn₀⟩ := ((present_iff_fibreResolvent_eigenvalue _ (affineField_bounded A B hA hB p.1)
    b hb ht k p.2 he').mp hpres).exists_hasEigenvector
  have ht' := complexAffineResolvent_real A B hA hB k p.1 hb ht
  have hx₀' : T (p.1 : ℂ) x₀ = ((p.2 : ℂ)+1)⁻¹ • x₀ := by
    change complexAffineResolvent A B hA hB k (p.1 : ℂ) x₀ = _
    rw [ht']; exact Module.End.mem_eigenspace_iff.mp hx₀
  let x := ((‖x₀‖ : ℂ)⁻¹) • x₀
  have hnx : ‖x‖ = 1 := by simp [x, norm_smul, (norm_pos_iff.mpr hn₀).ne']
  have hx : T (p.1 : ℂ) x = ((p.2 : ℂ)+1)⁻¹ • x := by dsimp only [x]; rw [map_smul,hx₀',smul_comm]
  obtain ⟨y,hny,hy,hxy⟩ := hp x hnx hx
  obtain ⟨hu,huw⟩ := graphLift_eigensolution A B hA hB k p hb ht he' x hx
  obtain ⟨hv,hvw⟩ := graphLift_eigensolution A B hA hB k (s,E) ha hell he y hy
  refine ⟨G p x, G (s,E) y, (congrArg norm hu).trans hnx, (congrArg norm hv).trans hny, huw, hvw, ?_⟩
  apply lt_of_le_of_lt (linmap_pair_bound _ _ _ _ hnx)
  have hden : 0 < 2*(‖G (s,E)‖+1) := by positivity
  have hxy' := (lt_div_iff₀ hden).mp hxy
  nlinarith only [hxy', hg', norm_nonneg (x-y)]

end PeriodicAcoustic
