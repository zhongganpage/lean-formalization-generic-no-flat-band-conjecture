import PeriodicAcoustic.Class39FiniteAxialTruncation

/-! A common summable envelope chooses the finite physical trace and its
norm bound simultaneously for the entire family. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators Classical Topology

namespace PeriodicAcoustic.Class39

open Class38

attribute [local instance] circleHaarMeasureSpace

/-- The tail outside increasing symmetric integer intervals tends to zero
for any summable envelope. -/
theorem eventually_axialEnvelope_tail_lt (e : ℤ → ℝ) (he : Summable e)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, (∑' j : ↥((↑(Finset.Icc (-(M:ℤ)) (M:ℤ)) : Set ℤ)ᶜ), e j) < ε := by
  have hfin : ∀ᶠ S : Finset ℤ in atTop, (∑' j, e j)-ε < ∑ j ∈ S, e j :=
    he.hasSum.eventually (Ioi_mem_nhds (sub_lt_self _ hε))
  obtain ⟨S,hS⟩ := eventually_atTop.mp hfin
  refine eventually_atTop.mpr ⟨S.sup Int.natAbs,?_⟩
  intro M hM
  let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
  have hsub : S ⊆ J := by
    intro r hr
    have hb : r.natAbs ≤ M := (Finset.le_sup (f := Int.natAbs) hr).trans hM
    have hc : (r.natAbs : ℤ) ≤ (M:ℤ) := Int.ofNat_le.mpr hb
    have hb' : |r| ≤ (M:ℤ) := Int.natCast_natAbs r ▸ hc
    exact Finset.mem_Icc.mpr (abs_le.mp hb')
  have h := hS J hsub
  rw [← he.sum_add_tsum_compl (s := J)] at h
  change (∑' j : ↥((↑J : Set ℤ)ᶜ), e j) < ε
  linarith only [h]

theorem omittedAxialOperator_norm_le (N : ℕ) (W : AxialBlockFamily) (e : ℤ → ℝ)
    (he : ∀ j, 0 ≤ e j) (hs : Summable e)
    (hW : ∀ j r, r ∈ omittedAxialLagRows N j → ‖projectedAxialBlock W r (r-j)‖ ≤ e j) :
    ‖omittedAxialOperator N W‖ ≤ ∑' j, e j := by
  have hl (j : ℤ) := omittedAxialLag_opNorm_le N W j (he j) (hW j)
  have hh : Summable (fun j => ‖omittedAxialLag N W j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hl hs
  exact (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum hl hs)

/-- Under a uniform lag envelope the finite matrix is supported on its
trace and has norm bounded by the total envelope. -/
theorem finiteOmittedAxialMatrix_bound_supported
    (N : ℕ) (J : Finset ℤ) (W : AxialBlockFamily) (e : ℤ → ℝ)
    (he : ∀ j, 0 ≤ e j) (hs : Summable e)
    (hW : ∀ j r, r ∈ omittedAxialLagRows N j → ‖projectedAxialBlock W r (r-j)‖ ≤ e j) :
    let K := finiteOmittedAxialMatrix N J W
    let P := finiteAxialTrace J
    ‖K‖ ≤ ∑' j, e j ∧ P.comp (K.comp P) = K := by
  dsimp only
  let P := finiteAxialTrace J
  let A := omittedAxialOperator N W
  rw [finiteOmittedAxialMatrix_eq_compression _ _ _ e he hs hW]
  have hP : ‖P‖ ≤ 1 := finiteAxialTrace_norm_le J
  constructor
  · calc
      ‖P.comp (A.comp P)‖ ≤ ‖P‖*‖A.comp P‖ := P.opNorm_comp_le _
      _ ≤ 1*‖A.comp P‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ = ‖A.comp P‖ := one_mul _
      _ ≤ ‖A‖*‖P‖ := A.opNorm_comp_le P
      _ ≤ ‖A‖*1 := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = ‖A‖ := mul_one _
      _ ≤ _ := omittedAxialOperator_norm_le N W e he hs hW
  · ext1 f
    simp only [ContinuousLinearMap.comp_apply,finiteAxialTrace_idempotent]

/-- A single finite truncation controls the discarded norm uniformly over
any family with the given nonnegative summable lag budget. -/
theorem exists_uniform_finiteOmittedAxialMatrix_tail_lt
    (N : ℕ) (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j) (hs : Summable e) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ W : AxialBlockFamily,
      (∀ j r, r ∈ omittedAxialLagRows N j → ‖projectedAxialBlock W r (r-j)‖ ≤ e j) →
      let J := Finset.Icc (-(N:ℤ)-(M:ℤ)) ((N:ℤ)+(M:ℤ))
      ‖omittedAxialOperator N W-finiteOmittedAxialMatrix N J W‖ < δ := by
  have hh := eventually_axialEnvelope_tail_lt e hs (show 0 < δ/2 by positivity)
  obtain ⟨M,hM⟩ := hh.exists
  refine ⟨M,fun W hW => ?_⟩
  exact (finiteOmittedAxialMatrix_tail_le N M W e he hs hW).trans_lt (by linarith only [hM])

end PeriodicAcoustic.Class39
