import PeriodicAcoustic.Class59LowDisk
import Mathlib.Analysis.Normed.Lp.lpHolder

/-! Reflected pair projections on the transverse Fourier Hilbert space.
They preserve the exact norm decomposition, diagonal masks, and the free
kinetic residual. -/

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace

namespace PeriodicAcoustic.Class59

abbrev ReflectedBlocks (ι : Type*) [Fintype ι] :=
  TransverseBlockL2 (EuclideanSpace ℂ (ι × Bool))

variable {ι : Type*} [Fintype ι]

private def pairProjectionLinear (i : ι) :
    EuclideanSpace ℂ (ι × Bool) →ₗ[ℂ] EuclideanSpace ℂ Bool where
  toFun v := WithLp.toLp 2 (fun s => v (i,s))
  map_add' v w := by ext s; rfl
  map_smul' a v := by ext s; rfl

private theorem pairProjectionLinear_norm_le (i : ι) (v : EuclideanSpace ℂ (ι × Bool)) :
    ‖pairProjectionLinear i v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  change (∑ s : Bool, ‖v (i,s)‖ ^ 2) ≤ ∑ j : ι, ∑ s : Bool, ‖v (j,s)‖ ^ 2
  exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun s _ => sq_nonneg ‖v (j,s)‖))
    (Finset.mem_univ i)

/-- Projection onto a fixed pair of the finite Euclidean block. -/
def pairProjection (i : ι) :
    EuclideanSpace ℂ (ι × Bool) →L[ℂ] EuclideanSpace ℂ Bool :=
  (pairProjectionLinear i).mkContinuous 1 (fun v => by simpa using pairProjectionLinear_norm_le i v)

@[simp] theorem pairProjection_apply (i : ι) (v : EuclideanSpace ℂ (ι × Bool)) (s : Bool) :
    pairProjection i v s = v (i,s) := rfl

/-- Extract a whole reflected pair of transverse sequences. -/
def transversePair (i : ι) : ReflectedBlocks ι →L[ℂ] TransverseBlockL2 (EuclideanSpace ℂ Bool) :=
  lp.mapCLM 2 (fun _ => pairProjection i) (by norm_num)
    (fun _ => LinearMap.mkContinuous_norm_le _ (by norm_num) _)

@[simp] theorem transversePair_apply (i : ι) (v : ReflectedBlocks ι) (m : TransverseMode) :
    transversePair i v m = pairProjection i (v m) := rfl

private theorem coordProjection_norm_le (i : ι × Bool) :
    ‖(PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι × Bool => ℂ) i)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  simpa only [PiLp.proj_apply, one_mul] using PiLp.norm_apply_le v i

/-- Extract one scalar axial sequence. -/
def transverseCoordinate (i : ι × Bool) : ReflectedBlocks ι →L[ℂ] TransverseBlockL2 ℂ :=
  lp.mapCLM 2 (fun _ => PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι × Bool => ℂ) i)
    (by norm_num) (fun _ => coordProjection_norm_le i)

@[simp] theorem transverseCoordinate_apply (i : ι × Bool) (v : ReflectedBlocks ι)
    (m : TransverseMode) : transverseCoordinate i v m = v m i := rfl

theorem transversePair_norm_sq (i : ι) (v : ReflectedBlocks ι) :
    ‖transversePair i v‖ ^ 2 = ∑ s : Bool, ‖transverseCoordinate (i,s) v‖ ^ 2 := by
  have h := hasSum_sum (s := (Finset.univ : Finset Bool)) (fun s _ =>
    (transverseBlock_summable_sq (transverseCoordinate (i,s) v)).hasSum)
  rw [transverseBlock_norm_sq]
  simp_rw [transverseBlock_norm_sq (transverseCoordinate (_,_) v)]
  refine (h.congr_fun (fun m => ?_)).tsum_eq
  simp [EuclideanSpace.norm_sq_eq]

theorem transversePair_inner_sum (v w : ReflectedBlocks ι) :
    ⟪v,w⟫_ℂ = ∑ i, ⟪transversePair i v,transversePair i w⟫_ℂ := by
  have h := hasSum_sum (s := (Finset.univ : Finset ι)) (fun i _ =>
    lp.hasSum_inner (𝕜 := ℂ) (transversePair i v) (transversePair i w))
  have hs : HasSum (fun m : TransverseMode => ⟪v m,w m⟫_ℂ)
      (∑ i, ⟪transversePair i v,transversePair i w⟫_ℂ) := h.congr_fun (fun m => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type])
  exact (lp.hasSum_inner (𝕜 := ℂ) v w).unique hs

theorem transversePair_inner_abs_le (v w : ReflectedBlocks ι) :
    |(⟪v,w⟫_ℂ).re| ≤ ∑ i, ‖transversePair i v‖ * ‖transversePair i w‖ := by
  rw [transversePair_inner_sum]
  change |Complex.reAddGroupHom (∑ i, ⟪transversePair i v,transversePair i w⟫_ℂ)| ≤ _
  rw [map_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))

theorem transversePair_restriction (i : ι) (P : TransverseMode → Prop) (v : ReflectedBlocks ι) :
    transversePair i (transverseBlockRestriction P v) =
      transverseBlockRestriction P (transversePair i v) := by
  apply lp.ext
  funext m
  by_cases hm : P m
  · rw [transverseBlockRestriction_of_mem _ _ hm, transversePair_apply,
      transverseBlockRestriction_of_mem _ _ hm, transversePair_apply]
  · rw [transverseBlockRestriction_of_not_mem _ _ hm, transversePair_apply,
      transverseBlockRestriction_of_not_mem _ _ hm, map_zero]

theorem transversePair_freeDomain (β : TransversePhase) (i : ι) (v : ReflectedBlocks ι)
    (hv : transverseBlockFreeDomain β v) : transverseBlockFreeDomain β (transversePair i v) := by
  have h := transverseBlock_summable_sq (transversePair i (transverseBlockFreeApply β v hv))
  simpa only [transverseBlockFreeDomain, transversePair_apply, transverseBlockFreeApply_coeff,
    map_smul] using h

theorem transversePair_freeResidual (β : TransversePhase) (e : ℝ) (i : ι)
    (v : ReflectedBlocks ι) (hv : transverseBlockFreeDomain β v) :
    transversePair i (transverseBlockFreeApply β v hv - (e : ℂ) • v) =
      transverseBlockFreeApply β (transversePair i v) (transversePair_freeDomain β i v hv) -
        (e : ℂ) • transversePair i v := by
  apply lp.ext
  funext m
  simp only [map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    transversePair_apply, transverseBlockFreeApply_coeff]

theorem transversePair_low_norm_le (β : TransversePhase) (e : ℝ) (i : ι)
    (v : ReflectedBlocks ι) (hv : transverseBlockFreeDomain β v) :
    ‖transversePair i (transverseBlockRestriction (lowTransverse β e) v)‖ ≤
      ‖transversePair i (transverseBlockFreeApply β v hv - (e : ℂ) • v)‖ / (diskWidth : ℝ) := by
  rw [transversePair_restriction, transversePair_freeResidual β e i v hv]
  exact transverseBlockRestriction_low_norm_le β e (transversePair i v)
    (transversePair_freeDomain β i v hv)

/-- The complementary masks partition the squared norm. -/
theorem transverseRestriction_sq_add_compl {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (P : TransverseMode → Prop) (u : TransverseBlockL2 V) :
    ‖transverseBlockRestriction P u‖ ^ 2 +
      ‖transverseBlockRestriction (fun m => ¬ P m) u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [transverseBlock_norm_sq, transverseBlock_norm_sq, transverseBlock_norm_sq,
    ← (transverseBlock_summable_sq _).tsum_add (transverseBlock_summable_sq _)]
  apply tsum_congr
  intro m
  classical
  by_cases hm : P m
  · rw [transverseBlockRestriction_of_mem _ _ hm,
      transverseBlockRestriction_of_not_mem _ _ (not_not_intro hm)]
    simp
  · rw [transverseBlockRestriction_of_not_mem _ _ hm, transverseBlockRestriction_of_mem _ _ hm]
    simp

theorem transverseRestriction_norm_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (P : TransverseMode → Prop) (u : TransverseBlockL2 V) :
    ‖transverseBlockRestriction P u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := transverseRestriction_sq_add_compl P u
  linarith only [h, sq_nonneg ‖transverseBlockRestriction (fun m => ¬ P m) u‖]

theorem transverseRestriction_add_compl {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (P : TransverseMode → Prop) (u : TransverseBlockL2 V) :
    transverseBlockRestriction P u + transverseBlockRestriction (fun m => ¬ P m) u = u := by
  apply lp.ext
  funext m
  simp only [lp.coeFn_add, Pi.add_apply]
  classical
  by_cases hm : P m
  · rw [transverseBlockRestriction_of_mem _ _ hm,
      transverseBlockRestriction_of_not_mem _ _ (not_not_intro hm), add_zero]
  · rw [transverseBlockRestriction_of_not_mem _ _ hm, transverseBlockRestriction_of_mem _ _ hm,
      zero_add]

theorem transverseRestriction_inner_diagonal_compl {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (P : TransverseMode → Prop)
    (D : V →L[ℂ] V) (u v : TransverseBlockL2 V) :
    ⟪transverseDiagonalBlock D (transverseBlockRestriction (fun m => ¬ P m) u),
      transverseBlockRestriction P v⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  calc
    _ = ∑' _ : TransverseMode, (0 : ℂ) := by
      apply tsum_congr
      intro m
      classical
      by_cases hm : P m
      · rw [transverseDiagonalBlock_apply,
          transverseBlockRestriction_of_not_mem _ _ (not_not_intro hm), map_zero, inner_zero_left]
      · rw [transverseBlockRestriction_of_not_mem _ _ hm, inner_zero_right]
    _ = 0 := tsum_zero

end PeriodicAcoustic.Class59
