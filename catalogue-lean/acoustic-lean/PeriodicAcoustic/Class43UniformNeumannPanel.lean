import PeriodicAcoustic.Class43ApproximatePanel
import Mathlib.Analysis.SpecificLimits.Basic

/-! A common finite approximation order for compact families in Class 43. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace
attribute [local instance] graphNormedSpace lowNormedSpace exteriorNormedSpace

set_option backward.isDefEq.respectTransparency false

/-- The finite graph Schur approximation with the positive exterior scaling. -/
def approximateGraphSchur (S : Finset Index) (T : GraphEnd) (Γ : ℝ) (m : ℕ) :
    lowGraph 0 S →L[ℂ] lowGraph 0 S :=
  graphSchurWithInverse S T
    (finiteNeumannInverse (H := exteriorGraph 0 S) (graphExterior S T) Γ m)

/-- The common operator error for graph pencils whose norms are bounded by M. -/
def schurOperatorError (γ Γ M : ℝ) (m : ℕ) : ℝ :=
  M^2*(γ⁻¹*(1-γ/Γ)^(m+1))

/-- The common determinant error from the finite-dimensional Lipschitz bound. -/
def schurDeterminantError (S : Finset Index) (γ Γ M C : ℝ) (m : ℕ) : ℝ :=
  (S.card : ℝ)*C^(S.card-1)*schurOperatorError γ Γ M m

private theorem schurOperatorError_tendsto_zero {γ Γ : ℝ} (hγ : 0 < γ) (hγΓ : γ ≤ Γ)
    (M : ℝ) : Tendsto (schurOperatorError γ Γ M) atTop (𝓝 0) := by
  have hΓ : 0 < Γ := hγ.trans_le hγΓ
  have hr₀ : 0 ≤ 1-γ/Γ := sub_nonneg.mpr ((div_le_one hΓ).mpr hγΓ)
  have hr₁ : 1-γ/Γ < 1 := sub_lt_self _ (div_pos hγ hΓ)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun m : ℕ => M^2*(γ⁻¹*(1-γ/Γ)^(m+1))) atTop (𝓝 0)
  simpa only [Function.comp_apply,mul_zero] using (ht.const_mul γ⁻¹).const_mul (M^2)

private theorem schurDeterminantError_tendsto_zero (S : Finset Index) {γ Γ : ℝ}
    (hγ : 0 < γ) (hγΓ : γ ≤ Γ) (M C : ℝ) :
    Tendsto (schurDeterminantError S γ Γ M C) atTop (𝓝 0) := by
  change Tendsto (fun m : ℕ => (S.card : ℝ)*C^(S.card-1)*schurOperatorError γ Γ M m) atTop (𝓝 0)
  simpa only [mul_zero] using
    (schurOperatorError_tendsto_zero hγ hγΓ M).const_mul ((S.card : ℝ)*C^(S.card-1))

private theorem exteriorSymmetric (S : Finset Index) (T : GraphEnd)
    (hs : ∀ x y : formGraph 0, inner ℂ (T x) y = inner ℂ x (T y)) :
    ∀ x y : exteriorGraph 0 S,
      inner ℂ (graphExterior S T x) y = inner ℂ x (graphExterior S T y) := by
  intro x y
  change inner ℂ ((exteriorGraph 0 S).orthogonalProjectionOnto (T x)) y =
    inner ℂ x ((exteriorGraph 0 S).orthogonalProjectionOnto (T y))
  rw [(exteriorGraph 0 S).inner_orthogonalProjectionOnto_eq_of_mem_right,
    (exteriorGraph 0 S).inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hs x y

private theorem exteriorUpper_of_norm_le (S : Finset Index) (T : GraphEnd) {Γ : ℝ}
    (hT : ‖T‖ ≤ Γ) (x : exteriorGraph 0 S) :
    (inner ℂ x (graphExterior S T x)).re ≤ Γ*‖x‖^2 := by
  change (inner ℂ x ((exteriorGraph 0 S).orthogonalProjectionOnto (T x))).re ≤ _
  rw [(exteriorGraph 0 S).inner_orthogonalProjectionOnto_eq_of_mem_left]
  calc
    _ ≤ ‖inner ℂ (x : formGraph 0) (T x)‖ := Complex.re_le_norm _
    _ ≤ ‖(x : formGraph 0)‖*‖T x‖ := norm_inner_le_norm _ _
    _ ≤ ‖(x : formGraph 0)‖*(Γ*‖(x : formGraph 0)‖) :=
      mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by change ‖x‖*(Γ*‖x‖) = Γ*‖x‖^2; ring

private theorem norm_approximateGraphSchur_error (S : Finset Index) (T : GraphEnd)
    (hs : ∀ x y : formGraph 0, inner ℂ (T x) y = inner ℂ x (T y))
    {γ Γ M : ℝ} (hγ : 0 < γ) (hγΓ : γ ≤ Γ) (hM : ‖T‖ ≤ M) (hMΓ : M ≤ Γ)
    (hlo : ∀ x : exteriorGraph 0 S, γ*‖x‖^2 ≤ (inner ℂ x (graphExterior S T x)).re) (m : ℕ) :
    ‖graphSchur S T-approximateGraphSchur S T Γ m‖ ≤ schurOperatorError γ Γ M m := by
  have h := graphSchur_finiteNeumann_error S T (exteriorSymmetric S T hs) hγ hγΓ hlo
    (exteriorUpper_of_norm_le S T (hM.trans hMΓ)) m
  refine h.trans ?_
  unfold schurOperatorError
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hM 2)
  exact mul_nonneg (inv_nonneg.mpr hγ.le)
    (pow_nonneg (sub_nonneg.mpr ((div_le_one (hγ.trans_le hγΓ)).mpr hγΓ)) _)

set_option maxHeartbeats 1100000 in
/-- From uniform exterior, pencil and Schur bounds, one order gives
both a common approximating norm bound and determinant error below any
prescribed positive margin. -/
theorem exists_neumannOrder_of_uniform_bounds {X : Type*} (S : Finset Index) (T : X → GraphEnd)
    (hs : ∀ p x y, inner ℂ (T p x) y = inner ℂ x (T p y))
    {γ Γ M B g : ℝ} (hγ : 0 < γ) (hγΓ : γ ≤ Γ) (hMΓ : M ≤ Γ)
    (hM : ∀ p, ‖T p‖ ≤ M) (hB : ∀ p, ‖graphSchur S (T p)‖ ≤ B)
    (hlo : ∀ p (x : exteriorGraph 0 S), γ*‖x‖^2 ≤ (inner ℂ x (graphExterior S (T p) x)).re)
    (hg : 0 < g) :
    ∃ m, schurDeterminantError S γ Γ M (B+1) m < g/2 ∧
      ∀ p, ‖approximateGraphSchur S (T p) Γ m‖ ≤ B+1 ∧
        ‖(graphSchur S (T p)).det-(approximateGraphSchur S (T p) Γ m).det‖ ≤
          schurDeterminantError S γ Γ M (B+1) m := by
  have hopp := (schurOperatorError_tendsto_zero hγ hγΓ M).eventually_lt_const zero_lt_one
  have hdet := (schurDeterminantError_tendsto_zero S hγ hγΓ M (B+1)).eventually_lt_const (half_pos hg)
  obtain ⟨m,hmop,hmdet⟩ := (hopp.and hdet).exists
  refine ⟨m,hmdet,fun p => ?_⟩
  let U := graphSchur S (T p)
  let V := approximateGraphSchur S (T p) Γ m
  have hdiff : ‖U-V‖ ≤ schurOperatorError γ Γ M m :=
    norm_approximateGraphSchur_error S (T p) (hs p) hγ hγΓ (hM p) hMΓ (hlo p) m
  have hV : ‖V‖ ≤ B+1 := by
    rw [show V = U-(U-V) by abel]
    exact (norm_sub_le _ _).trans (add_le_add (hB p) (hdiff.trans hmop.le))
  have hU : ‖U‖ ≤ B+1 := (hB p).trans (le_add_of_nonneg_right zero_le_one)
  have hd := @norm_det_sub_le_of_norm_le (lowGraph 0 S) _ (Submodule.innerProductSpace _)
    _ U V (B+1) hU hV
  have hC : 0 ≤ B+1 := (norm_nonneg U).trans hU
  refine ⟨hV,hd.trans ?_⟩
  rw [schurDeterminantError,lowGraph_finrank]
  exact mul_le_mul_of_nonneg_left hdiff (by positivity)

/-- The actual real graph pencil for a phase on the rational panel. -/
def panelPencil {X : Type*} (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (q : RationalPhase) (p : X × ℝ) : GraphEnd :=
  formPencil (A p.1) (hA p.1) p.2 (normalizedRationalRealPhase q)

/-- A finite common-order certificate with explicit uniform exterior, norm,
and approximate determinant bounds. -/
structure UniformNeumannDeterminantPanel {X : Type*} (A : X → Field)
    (hA : ∀ x, BoundedField (A x)) (K : Set (X × ℝ)) where
  cutoff : ℕ
  order : ℕ
  phases : Finset RationalPhase
  lower : ℝ
  upper : ℝ
  pencilNorm : ℝ
  effectiveNorm : ℝ
  lower_pos : 0 < lower
  lower_le_upper : lower ≤ upper
  pencilNorm_nonneg : 0 ≤ pencilNorm
  pencilNorm_le_upper : pencilNorm ≤ upper
  exteriorLowerBound : ∀ q ∈ phases, ∀ p ∈ K, ∀ u : exteriorGraph 0 (modeCube cutoff),
    lower * ‖u‖^2 ≤ (inner ℂ u (graphExterior (modeCube cutoff) (panelPencil A hA q p) u)).re
  pencilBound : ∀ q ∈ phases, ∀ p ∈ K, ‖panelPencil A hA q p‖ ≤ pencilNorm
  schurBound : ∀ q ∈ phases, ∀ p ∈ K, ‖graphSchur (modeCube cutoff) (panelPencil A hA q p)‖ ≤ effectiveNorm
  approximateSchurBound : ∀ q ∈ phases, ∀ p ∈ K,
    ‖approximateGraphSchur (modeCube cutoff) (panelPencil A hA q p) upper order‖ ≤ effectiveNorm
  determinantMargin : ∀ p ∈ K, ∃ q ∈ phases,
    schurDeterminantError (modeCube cutoff) lower upper pencilNorm effectiveNorm order <
      ‖(approximateGraphSchur (modeCube cutoff) (panelPencil A hA q p) upper order).det‖

private theorem exists_finite_common_nonnegative_bound {Y ι : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [Fintype ι] (f : ι → Y → ℝ) (hc : ∀ i, Continuous (f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i y, f i y ≤ C := by
  obtain ⟨b,hb⟩ : ∃ b : ι → ℝ, ∀ i, 0 ≤ b i ∧ ∀ y, f i y ≤ b i := by
    have h (i : ι) : ∃ b : ℝ, 0 ≤ b ∧ ∀ y, f i y ≤ b := by
      obtain ⟨v,hv⟩ := (isCompact_univ.image (hc i)).bddAbove
      exact ⟨max v 0,le_max_right _ _,fun y => (hv ⟨y,mem_univ y,rfl⟩).trans (le_max_left _ _)⟩
    choose b hb using h
    exact ⟨b,hb⟩
  refine ⟨∑ i, b i,Finset.sum_nonneg (fun i _ => (hb i).1),fun i y => ?_⟩
  exact ((hb i).2 y).trans
    (Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => (hb j).1) (Finset.mem_univ i))

set_option maxHeartbeats 1600000 in
/-- An exact common-cutoff panel with a uniform coercive exterior and
positive determinant margin yields one uniformly certified Neumann order. -/
theorem uniformNeumannDeterminantPanel_of_exact {X : Type*} [TopologicalSpace X]
    (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j))
    {K : Set (X × ℝ)} (hK : IsCompact K)
    (hsym : ∀ p ∈ K, ∀ x i j, A p.1 x i j = A p.1 x j i)
    (N : ℕ) (Q : Finset RationalPhase) {γ g : ℝ} (hγ : 0 < γ) (hg : 0 < g)
    (hlo : ∀ q ∈ Q, ∀ p ∈ K, ∀ u : exteriorGraph 0 (modeCube N),
      γ*‖u‖^2 ≤ (inner ℂ u (graphExterior (modeCube N) (panelPencil A hA q p) u)).re)
    (hgap : ∀ p ∈ K, ∃ q ∈ Q, g ≤ ‖(graphSchur (modeCube N) (panelPencil A hA q p)).det‖) :
    Nonempty (UniformNeumannDeterminantPanel A hA K) := by
  let S := modeCube N
  let T (q : Q) (p : K) := panelPencil A hA q p
  let G (q : Q) (p : K) := graphSchur S (T q p)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hT (q : Q) : Continuous (T q) :=
    (continuous_parametric_formPencil A hA hc _).comp continuous_subtype_val
  have hExt (q : Q) (p : K) : IsUnit (graphExterior S (T q p)) := by
    have hco : @ComplexCoercive (exteriorGraph 0 S) _ (Submodule.innerProductSpace _)
        (graphExterior S (T q p)) γ := hlo q q.2 p p.2
    exact @ComplexCoercive.isUnit_operator (exteriorGraph 0 S) _
      (Submodule.innerProductSpace _) _ (graphExterior S (T q p)) γ hco hγ
  have hG (q : Q) : Continuous (G q) := continuous_graphSchur_of_unit S (hT q) (hExt q)
  obtain ⟨M,hM₀,hM⟩ := exists_finite_common_nonnegative_bound (fun q (p : K) => ‖T q p‖)
    (fun q => (@continuous_norm GraphEnd _).comp (hT q))
  obtain ⟨B,_,hB⟩ := exists_finite_common_nonnegative_bound (fun q (p : K) => ‖G q p‖)
    (fun q => (hG q).norm)
  let Γ := max γ M
  have hγΓ : γ ≤ Γ := le_max_left _ _
  have hMΓ : M ≤ Γ := le_max_right _ _
  let U (p : Q × K) : GraphEnd := T p.1 p.2
  have hsymU (p : Q × K) (x y : formGraph 0) : inner ℂ (U p x) y = inner ℂ x (U p y) :=
    Inertia.formPencil_symmetric _ _ (hsym p.2 p.2.2) _ _ x y
  obtain ⟨m,hm,herr⟩ := exists_neumannOrder_of_uniform_bounds S U hsymU hγ hγΓ hMΓ
    (fun p => hM p.1 p.2) (fun p => hB p.1 p.2) (fun p => hlo p.1 p.1.2 p.2 p.2.2) hg
  refine ⟨{
    cutoff := N
    order := m
    phases := Q
    lower := γ
    upper := Γ
    pencilNorm := M
    effectiveNorm := B+1
    lower_pos := hγ
    lower_le_upper := hγΓ
    pencilNorm_nonneg := hM₀
    pencilNorm_le_upper := hMΓ
    exteriorLowerBound := hlo
    pencilBound := fun q hq p hp => hM ⟨q,hq⟩ ⟨p,hp⟩
    schurBound := fun q hq p hp => (hB ⟨q,hq⟩ ⟨p,hp⟩).trans (le_add_of_nonneg_right zero_le_one)
    approximateSchurBound := fun q hq p hp => (herr (⟨q,hq⟩,⟨p,hp⟩)).1
    determinantMargin := ?_ }⟩
  intro p hp
  obtain ⟨q,hq,hqg⟩ := hgap p hp
  refine ⟨q,hq,?_⟩
  let w : Q × K := (⟨q,hq⟩,⟨p,hp⟩)
  let a := (graphSchur S (U w)).det
  let b := (approximateGraphSchur S (U w) Γ m).det
  let err := schurDeterminantError S γ Γ M (B+1) m
  have hab : ‖a-b‖ ≤ err := (herr w).2
  have htri : ‖a‖ ≤ ‖a-b‖+‖b‖ := by
    simpa only [sub_add_cancel] using norm_add_le (a-b) b
  change err < ‖b‖
  have hqg' : g ≤ ‖a‖ := hqg
  change err < g/2 at hm
  linarith only [hab,htri,hqg',hm]

/-- The same panel omits the energy at one of its chosen phases for each
material–energy pair. -/
theorem UniformNeumannDeterminantPanel.omits {X : Type*} {A : X → Field}
    {hA : ∀ x, BoundedField (A x)} {K : Set (X × ℝ)}
    (P : UniformNeumannDeterminantPanel A hA K)
    (hsym : ∀ p ∈ K, ∀ x i j, A p.1 x i j = A p.1 x j i) :
    ∀ p ∈ K, ∃ q ∈ P.phases, ¬ Present (A p.1) (normalizedRationalRealPhase q) p.2 := by
  intro p hp
  obtain ⟨q,hq,hgap⟩ := P.determinantMargin p hp
  refine ⟨q,hq,?_⟩
  let T := panelPencil A hA q p
  let S := modeCube P.cutoff
  have hs : ∀ x y : formGraph 0, inner ℂ (T x) y = inner ℂ x (T y) :=
    Inertia.formPencil_symmetric _ _ (hsym p hp) _ _
  have hM := P.pencilBound q hq p hp
  have hC := P.schurBound q hq p hp
  have hB := P.approximateSchurBound q hq p hp
  have hΓ : 0 < P.upper := P.lower_pos.trans_le P.lower_le_upper
  apply not_present_of_neumann_determinant_margin _ _ _ _ S P.order P.lower_pos P.lower_le_upper
    (exteriorSymmetric S T hs) (P.exteriorLowerBound q hq p hp)
    (exteriorUpper_of_norm_le S T (hM.trans P.pencilNorm_le_upper)) hC hB
  refine lt_of_le_of_lt ?_ hgap
  unfold schurDeterminantError schurOperatorError
  change (S.card : ℝ)*P.effectiveNorm^(S.card-1)*
      (‖T‖^2*(P.lower⁻¹*(1-P.lower/P.upper)^(P.order+1))) ≤ _
  have hc₀ := (norm_nonneg _).trans hC
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg T) hM 2)
  exact mul_nonneg (inv_nonneg.mpr P.lower_pos.le)
    (pow_nonneg (sub_nonneg.mpr ((div_le_one hΓ).mpr P.lower_le_upper)) _)

set_option maxHeartbeats 1500000 in
/-- The common-order approximate Schur certificate is necessary and
sufficient for nonflatness on the compact material–energy region. -/
theorem noFlatOn_compactPair_iff_uniformNeumannDeterminantPanel {X : Type*}
    [TopologicalSpace X] (A : X → Field) (hA : ∀ x, BoundedField (A x))
    (hc : ∀ i j, Continuous (fun x => fieldEntryCLM (A x) (hA x) i j))
    {K : Set (X × ℝ)} (hK : IsCompact K)
    (hsym : ∀ p ∈ K, ∀ x i j, A p.1 x i j = A p.1 x j i)
    {a : ℝ} (ha : 0 < a) (hell : ∀ p ∈ K, RealElliptic (A p.1) a) :
    (∀ p ∈ K, ¬ Flat (A p.1) p.2) ↔ Nonempty (UniformNeumannDeterminantPanel A hA K) := by
  constructor
  · intro hnf
    obtain ⟨N,Q,γ,g,hγ,hg,hlo,hgap⟩ :=
      (noFlatOn_compactPair_iff_finite_uniformSchurDeterminantPanel A hA hc hK ha hell).mp hnf
    exact uniformNeumannDeterminantPanel_of_exact A hA hc hK hsym N Q hγ hg
      (fun q hq p hp u => hlo q hq p hp u) hgap
  · rintro ⟨P⟩ p hp hflat
    obtain ⟨q,_,homit⟩ := P.omits hsym p hp
    exact homit (hflat _)

end PeriodicAcoustic.Class43
