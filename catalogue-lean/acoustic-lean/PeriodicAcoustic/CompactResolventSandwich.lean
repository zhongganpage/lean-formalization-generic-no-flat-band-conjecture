import PeriodicAcoustic.FibreResolvent

/-! Bounding the central graph inverse and compactly embedding the graph
on both sides gives operator-norm compactness of the physical resolvents. -/

noncomputable section

open Set Metric
open scoped InnerProductSpace

namespace PeriodicAcoustic

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Approximate the compact operator uniformly on the unit ball by its
orthogonal projection onto the span of a finite net of its image. -/
theorem compactOperator_exists_finite_projection (V : G →L[ℂ] H) (hV : IsCompactOperator V)
    {ε : ℝ} (hε : 0 < ε) : ∃ (S : Submodule ℂ H) (_ : FiniteDimensional ℂ S),
      ‖V - (S.subtypeL.comp S.orthogonalProjectionOnto).comp V‖ ≤ ε := by
  classical
  have hc := hV.isCompact_closure_image_closedBall 1
  have ht : TotallyBounded (V '' closedBall 0 1) := hc.totallyBounded.subset subset_closure
  obtain ⟨t,htf,hcover⟩ := Metric.totallyBounded_iff.mp ht ε hε
  let S := Submodule.span ℂ t
  let _ : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ htf
  refine ⟨S,inferInstance,?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hε.le
  intro x hx
  have hx' : x ∈ closedBall (0 : G) 1 := by simpa only [mem_closedBall,dist_zero_right,hx] using le_rfl (a := (1:ℝ))
  obtain ⟨z,hz,hclose⟩ := mem_iUnion₂.mp (hcover ⟨x,hx',rfl⟩)
  have hzS : z ∈ S := Submodule.subset_span hz
  change ‖V x - S.starProjection (V x)‖ ≤ ε
  rw [Submodule.starProjection_minimal]
  have hdist : ‖V x-z‖ < ε := by simpa only [mem_ball,dist_eq_norm] using hclose
  exact (ciInf_le ⟨0,forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨z,hzS⟩ : S)).trans hdist.le

variable [CompleteSpace G] [CompleteSpace H]

private theorem norm_sandwich_difference (V W : G →L[ℂ] H) (U : G →L[ℂ] G) :
    ‖V.comp (U.comp V.adjoint) - W.comp (U.comp W.adjoint)‖ ≤
      ‖V-W‖ * ‖U‖ * (‖V‖+‖W‖) := by
  have hsplit : V.comp (U.comp V.adjoint) - W.comp (U.comp W.adjoint) =
      (V-W).comp (U.comp V.adjoint) + W.comp (U.comp (V-W).adjoint) := by
    ext x
    simp only [sub_apply,add_apply,ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [hsplit]
  have hb₁ : ‖(V-W).comp (U.comp V.adjoint)‖ ≤ ‖V-W‖*(‖U‖*‖V‖) :=
    ((V-W).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      (by simpa using U.opNorm_comp_le V.adjoint) (norm_nonneg _))
  have hb₂ : ‖W.comp (U.comp (V-W).adjoint)‖ ≤ ‖W‖*(‖U‖*‖V-W‖) :=
    (W.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using U.opNorm_comp_le (V-W).adjoint) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add hb₁ hb₂).trans_eq (by ring))

/-- Uniformly bounded middle operators between a compact embedding and its
adjoint give a totally bounded family in operator norm. -/
theorem totallyBounded_compact_sandwich (V : G →L[ℂ] H) (hV : IsCompactOperator V)
    (M : ℝ) (hM : 0 ≤ M) :
    TotallyBounded {T : H →L[ℂ] H | ∃ U : G →L[ℂ] G, ‖U‖ ≤ M ∧ T = V.comp (U.comp V.adjoint)} := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let C := 4*((‖V‖+1)*(M+1))
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := ε/C
  have hδ : 0 < δ := div_pos hε hC
  obtain ⟨S,hS,hproj⟩ := compactOperator_exists_finite_projection V hV hδ
  let _ : FiniteDimensional ℂ S := hS
  let J : (S →L[ℂ] S) →ₗ[ℂ] (S →ₗ[ℂ] S) :=
    { toFun := ContinuousLinearMap.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have : FiniteDimensional ℂ (S →L[ℂ] S) := FiniteDimensional.of_injective J (by
    intro f g hfg
    apply ContinuousLinearMap.ext
    intro x
    exact DFunLike.congr_fun hfg x)
  let _ : ProperSpace (S →L[ℂ] S) := FiniteDimensional.proper ℂ (S →L[ℂ] S)
  let V₀ := S.orthogonalProjectionOnto.comp V
  let W := S.subtypeL.comp V₀
  have hV₀ : ‖V₀‖ ≤ ‖V‖ := (S.orthogonalProjectionOnto.opNorm_comp_le V).trans
    (mul_le_of_le_one_left (norm_nonneg _) S.orthogonalProjectionOnto_norm_le)
  have hW : ‖W‖ ≤ ‖V‖ := by
    apply (S.subtypeL.opNorm_comp_le V₀).trans _
    have h₁ : ‖S.subtypeL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp)
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans hV₀
  have hVW : ‖V-W‖ ≤ δ := by simpa only [W,V₀,ContinuousLinearMap.comp_assoc] using hproj
  let Q (T : S →L[ℂ] S) : H →L[ℂ] H := S.subtypeL.comp (T.comp S.subtypeL.adjoint)
  let L : Set (S →L[ℂ] S) := closedBall 0 (‖V‖^2*M)
  have hL : IsCompact (Q '' L) := (isCompact_closedBall _ _).image
    (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
  obtain ⟨t,ht,htCov⟩ := Metric.totallyBounded_iff.mp hL.totallyBounded (ε/2) (half_pos hε)
  refine ⟨t,ht,?_⟩
  rintro _ ⟨U,hU,rfl⟩
  let U₀ := V₀.comp (U.comp V₀.adjoint)
  have hU₀ : ‖U₀‖ ≤ ‖V‖^2*M := calc
    _ ≤ ‖V₀‖*(‖U‖*‖V₀‖) := (V₀.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (by simpa using U.opNorm_comp_le V₀.adjoint) (norm_nonneg _))
    _ ≤ ‖V‖*(M*‖V‖) := by gcongr
    _ = _ := by ring
  have hQU : Q U₀ = W.comp (U.comp W.adjoint) := by
    simp only [Q,U₀,W,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_assoc]
  have hnear : dist (V.comp (U.comp V.adjoint)) (Q U₀) < ε/2 := by
    rw [hQU,dist_eq_norm]
    refine (norm_sandwich_difference V W U).trans_lt ?_
    have hnon : 0 ≤ δ := hδ.le
    calc
      _ ≤ δ*M*(‖V‖+‖V‖) := by gcongr
      _ < δ*(C/2) := by
        rw [mul_assoc]
        apply mul_lt_mul_of_pos_left _ hδ
        dsimp [C]
        nlinarith [norm_nonneg V,mul_nonneg hM (norm_nonneg V)]
      _ = ε/2 := by dsimp [δ]; field_simp [hC.ne']
  have hm : U₀ ∈ L := by simpa only [L,mem_closedBall,dist_zero_right] using hU₀
  obtain ⟨T,hT,hTU⟩ := mem_iUnion₂.mp (htCov ⟨U₀,hm,rfl⟩)
  refine mem_iUnion₂.mpr ⟨T,hT,?_⟩
  exact (dist_triangle _ (Q U₀) _).trans_lt (by linarith only [hnear,mem_ball.mp hTU])

/-- The closure of the bounded sandwich family is compact. -/
theorem isCompact_closure_compact_sandwich (V : G →L[ℂ] H) (hV : IsCompactOperator V)
    (M : ℝ) (hM : 0 ≤ M) :
    IsCompact (closure {T : H →L[ℂ] H | ∃ U : G →L[ℂ] G, ‖U‖ ≤ M ∧ T = V.comp (U.comp V.adjoint)}) :=
  (totallyBounded_compact_sandwich V hV M hM).closure.isCompact_of_isClosed isClosed_closure

/-- A uniform bound on the actual graph inverse suffices for operator-norm
precompactness of the corresponding physical fibre resolvents. -/
theorem isCompact_closure_bounded_fibreResolvents (M : ℝ) (hM : 0 ≤ M) :
    IsCompact (closure {T : CellL2 →L[ℂ] CellL2 |
      ∃ (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (k : Phase),
        ‖(referenceFibreInverse A hA a ha hell k).toContinuousLinearMap‖ ≤ M ∧
          T = fibreResolvent A hA a ha hell k}) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_closure_compact_sandwich (formGraphValue 0) isCompactOperator_formGraphValue M hM) isClosed_closure
  apply closure_mono
  rintro T ⟨A,hA,a,ha,hell,k,hU,rfl⟩
  exact ⟨_,hU,rfl⟩

end PeriodicAcoustic
