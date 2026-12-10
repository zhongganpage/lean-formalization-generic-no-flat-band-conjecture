import PeriodicAcoustic.CompactResolventSandwich
import PeriodicAcoustic.CoerciveInverse

/-! Compact physical convergence from agreement on a dense test core. -/

noncomputable section

open Filter Set Metric
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class53

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Uniformly bounded graph operators that eventually agree on a dense
test set converge strongly on the entire graph. -/
theorem strong_tendsto_of_eventual_dense_agreement
    {ι : Type*} {l : Filter ι} (A : ι → G →L[ℂ] G) (A₀ : G →L[ℂ] G)
    (S : Set G) (hS : Dense S) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ᶠ i in l, ‖A i‖ ≤ M)
    (hAgree : ∀ w ∈ S, ∀ᶠ i in l, A i w = A₀ w) (x : G) :
    Tendsto (fun i => A i x) l (𝓝 (A₀ x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := M+‖A₀‖+1
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := ε/C
  have hδ : 0 < δ := div_pos hε hC
  obtain ⟨w,hw,hxw⟩ := Metric.mem_closure_iff.mp (hS x) δ hδ
  have hClose : ‖x-w‖ < δ := by simpa only [dist_eq_norm,dist_comm] using hxw
  filter_upwards [hBound,hAgree w hw] with i hi he
  rw [dist_eq_norm]
  have hsplit : A i x-A₀ x = A i (x-w)-A₀ (x-w) := by
    simp only [map_sub]
    rw [he]
    abel
  calc
    ‖A i x-A₀ x‖ ≤ (M+‖A₀‖)*‖x-w‖ := by
      rw [hsplit,add_mul]
      exact (norm_sub_le _ _).trans (add_le_add
        (((A i).le_opNorm _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))
        (A₀.le_opNorm _))
    _ ≤ C*‖x-w‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)
    _ < C*δ := mul_lt_mul_of_pos_left hClose hC
    _ = ε := by dsimp [δ]; field_simp

/-- Uniformly bounded inverse graph operators preserve strong
convergence, by the exact inverse identity on fixed vectors. -/
theorem inverse_strong_tendsto_of_strong_tendsto
    {ι : Type*} {l : Filter ι} (A K : ι → G →L[ℂ] G) (A₀ K₀ : G →L[ℂ] G)
    (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ᶠ i in l, ‖K i‖ ≤ M)
    (hLeft : ∀ i, (K i).comp (A i) = 1) (hRight : A₀.comp K₀ = 1)
    (hA : ∀ x : G, Tendsto (fun i => A i x) l (𝓝 (A₀ x))) (x : G) :
    Tendsto (fun i => K i x) l (𝓝 (K₀ x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε/(M+1) := div_pos hε (by positivity)
  filter_upwards [hBound,(Metric.tendsto_nhds.mp (hA (K₀ x))) _ hδ] with i hi hc
  have hl : K i (A i (K₀ x)) = K₀ x := congrArg (fun T : G →L[ℂ] G => T (K₀ x)) (hLeft i)
  have hr : A₀ (K₀ x) = x := congrArg (fun T : G →L[ℂ] G => T x) hRight
  rw [dist_eq_norm] at hc ⊢
  have hsplit : K i x-K₀ x = K i (A₀ (K₀ x)-A i (K₀ x)) := by rw [map_sub,hl,hr]
  have hc' : ‖A₀ (K₀ x)-A i (K₀ x)‖ < ε/(M+1) := by simpa only [norm_sub_rev] using hc
  rw [hsplit]
  calc
    _ ≤ ‖K i‖*‖A₀ (K₀ x)-A i (K₀ x)‖ := (K i).le_opNorm _
    _ ≤ (M+1)*‖A₀ (K₀ x)-A i (K₀ x)‖ :=
      mul_le_mul_of_nonneg_right (hi.trans (by linarith)) (norm_nonneg _)
    _ < (M+1)*(ε/(M+1)) := mul_lt_mul_of_pos_left hc' (by positivity)
    _ = ε := by field_simp

variable [CompleteSpace G] [CompleteSpace H]

/-- Compact physical embeddings upgrade strong convergence of uniformly
bounded graph operators to norm convergence of their physical sandwich. -/
theorem compact_sandwich_tendsto_of_strong_tendsto
    {ι : Type*} {l : Filter ι} (V : G →L[ℂ] H) (hV : IsCompactOperator V)
    (U : ι → G →L[ℂ] G) (U₀ : G →L[ℂ] G) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ᶠ i in l, ‖U i‖ ≤ M)
    (hStrong : ∀ x : G, Tendsto (fun i => U i x) l (𝓝 (U₀ x))) :
    Tendsto (fun i => V.comp ((U i).comp V.adjoint)) l (𝓝 (V.comp (U₀.comp V.adjoint))) := by
  let K := {T : H →L[ℂ] H | ∃ R : G →L[ℂ] G, ‖R‖ ≤ M ∧ T = V.comp (R.comp V.adjoint)}
  let F (i : ι) := V.comp ((U i).comp V.adjoint)
  let F₀ := V.comp (U₀.comp V.adjoint)
  have hK : IsCompact (closure K) := isCompact_closure_compact_sandwich V hV M hM
  have hMem : ∀ᶠ i in l, F i ∈ closure K :=
    hBound.mono fun i hi => subset_closure ⟨U i,hi,rfl⟩
  apply hK.tendsto_nhds_of_unique_mapClusterPt hMem
  intro W _ hCluster
  ext x : 1
  let ev := ContinuousLinearMap.apply ℂ H x
  have hEval : MapClusterPt (W x) l (fun i => F i x) :=
    hCluster.continuousAt_comp ev.continuous.continuousAt
  have hLimit : Tendsto (fun i => F i x) l (𝓝 (F₀ x)) :=
    V.continuous.continuousAt.tendsto.comp (hStrong (V.adjoint x))
  exact eq_of_nhds_neBot (hEval.clusterPt.mono hLimit).neBot

/-- Exact eventual agreement on a dense set of fixed graph tests is
sufficient for norm convergence of the uniformly bounded graph inverses
after the compact physical embedding. -/
theorem compact_inverse_sandwich_tendsto_of_eventual_dense_agreement
    {ι : Type*} {l : Filter ι} (V : G →L[ℂ] H) (hV : IsCompactOperator V)
    (A K : ι → G →L[ℂ] G) (A₀ K₀ : G →L[ℂ] G) (S : Set G) (hS : Dense S)
    (M₁ M₂ : ℝ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hA : ∀ᶠ i in l, ‖A i‖ ≤ M₁) (hK : ∀ᶠ i in l, ‖K i‖ ≤ M₂)
    (hAgree : ∀ w ∈ S, ∀ᶠ i in l, A i w = A₀ w)
    (hLeft : ∀ i, (K i).comp (A i) = 1) (hRight : A₀.comp K₀ = 1) :
    Tendsto (fun i => V.comp ((K i).comp V.adjoint)) l (𝓝 (V.comp (K₀.comp V.adjoint))) :=
  compact_sandwich_tendsto_of_strong_tendsto V hV K K₀ M₂ hM₂ hK
    (inverse_strong_tendsto_of_strong_tendsto A K A₀ K₀ M₂ hM₂ hK hLeft hRight
      (strong_tendsto_of_eventual_dense_agreement A A₀ S hS M₁ hM₁ hA hAgree))

/-- A common positive graph coercivity constant provides the inverse
bound required for norm convergence of the physical resolvents. -/
theorem coercive_compact_resolvents_tendsto_of_eventual_dense_agreement
    {ι : Type*} {l : Filter ι} (V : G →L[ℂ] H) (hV : IsCompactOperator V)
    (A : ι → G →L[ℂ] G) (A₀ : G →L[ℂ] G) (S : Set G) (hS : Dense S)
    (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ᶠ i in l, ‖A i‖ ≤ M)
    (hAgree : ∀ w ∈ S, ∀ᶠ i in l, A i w = A₀ w)
    {c : ℝ} (hc : 0 < c) (hA : ∀ i, ComplexCoercive (A i) c)
    (hA₀ : ComplexCoercive A₀ c) :
    Tendsto (fun i => V.comp (((hA i).equiv hc).symm.toContinuousLinearMap.comp V.adjoint)) l
      (𝓝 (V.comp ((hA₀.equiv hc).symm.toContinuousLinearMap.comp V.adjoint))) := by
  let K (i : ι) := ((hA i).equiv hc).symm.toContinuousLinearMap
  let K₀ := (hA₀.equiv hc).symm.toContinuousLinearMap
  have hLeft (i : ι) : (K i).comp (A i) = 1 := by
    ext x : 1
    exact ((hA i).equiv hc).symm_apply_apply x
  have hRight : A₀.comp K₀ = 1 := by
    ext x : 1
    exact (hA₀.equiv hc).apply_symm_apply x
  exact compact_inverse_sandwich_tendsto_of_eventual_dense_agreement V hV A K A₀ K₀ S hS
    M c⁻¹ hM (inv_pos.mpr hc).le hBound
    (Eventually.of_forall fun i => (hA i).norm_inverse_le hc) hAgree hLeft hRight

end PeriodicAcoustic.Class53
