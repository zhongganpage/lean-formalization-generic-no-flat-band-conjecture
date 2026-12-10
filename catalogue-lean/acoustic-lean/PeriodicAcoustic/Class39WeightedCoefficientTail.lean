import PeriodicAcoustic.Class38ConstantPhasePanel
import PeriodicAcoustic.Class35TransverseFibre
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Coefficientwise convergence and a uniform mass bound give convergence
against any weight that is uniformly small outside finite sets. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped Topology ENNReal

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The weighted mass is bounded by the exact contribution of a finite set
and the unweighted mass times an upper bound for its exterior weight. -/
theorem weighted_tsum_le_finset_add {ι : Type*} (c w : ι → ℝ)
    (hc : ∀ q, 0 ≤ c q) (hw : ∀ q, 0 ≤ w q) (hcs : Summable c)
    (S : Finset ι) {δ : ℝ} (hδ : 0 ≤ δ) (htail : ∀ q ∉ S, w q ≤ δ) :
    Summable (fun q => w q*c q) ∧
      (∑' q, w q*c q) ≤ (∑ q ∈ S, w q*c q)+δ*∑' q, c q := by
  classical
  let f (q : ι) := if q ∈ S then w q*c q else 0
  let g (q : ι) := δ*c q
  have hf : Summable f := summable_of_ne_finset_zero (s := S) fun q hq => ite_eq_right hq
  have hg : Summable g := hcs.mul_left δ
  have hnon (q : ι) : 0 ≤ w q*c q := mul_nonneg (hw q) (hc q)
  have hpt (q : ι) : w q*c q ≤ f q+g q := by
    by_cases hq : q ∈ S
    · simpa only [f,ite_eq_left hq,g] using le_add_of_nonneg_right (mul_nonneg hδ (hc q))
    · simpa only [f,ite_eq_right hq,g,zero_add] using mul_le_mul_of_nonneg_right (htail q hq) (hc q)
  have hs := Summable.of_nonneg_of_le hnon hpt (hf.add hg)
  have hsum : (∑' q, f q) = ∑ q ∈ S, w q*c q := by
    rw [tsum_eq_sum (s := S) (fun q hq => ite_eq_right hq)]
    exact Finset.sum_congr rfl (fun q hq => ite_eq_left hq)
  refine ⟨hs,(hs.tsum_le_tsum hpt (hf.add hg)).trans_eq ?_⟩
  rw [hf.tsum_add hg,hsum]
  simp only [g,tsum_mul_left]

/-- A uniformly bounded family of nonnegative masses that vanishes on
each fixed label converges to zero against a weight vanishing at infinity. -/
theorem tendsto_weighted_tsum_of_uniform_mass {ι κ : Type*} (l : Filter κ) (c : κ → ι → ℝ)
    (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ j q, 0 ≤ c j q) (hw : ∀ q, 0 ≤ w q)
    (hcs : ∀ j, Summable (c j)) (hmass : ∀ j, (∑' q, c j q) ≤ C)
    (hpoint : ∀ q, Tendsto (fun j => c j q) l (𝓝 0))
    (hweight : ∀ δ > 0, ∃ S : Finset ι, ∀ q ∉ S, w q ≤ δ) :
    Tendsto (fun j => ∑' q, w q*c j q) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*(C+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨S,hS⟩ := hweight δ hδ
  have hsum : Tendsto (fun j => ∑ q ∈ S, w q*c j q) l (𝓝 0) := by
    simpa only [mul_zero,Finset.sum_const_zero] using
      (tendsto_finsetSum S (fun q _ => tendsto_const_nhds.mul (hpoint q)))
  have hε₂ : 0 < ε/2 := div_pos hε (by norm_num)
  have hδC : δ*C ≤ ε/2 := calc
    _ ≤ δ*(C+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
    _ = _ := by dsimp only [δ]; field_simp [show (C+1 : ℝ) ≠ 0 by positivity]
  filter_upwards [hsum.eventually (Iio_mem_nhds hε₂)] with j hj
  change (∑ q ∈ S, w q*c j q) < ε/2 at hj
  have hjmass := (weighted_tsum_le_finset_add (c j) w (hc j) hw (hcs j) S hδ.le hS).2
  have htail := (mul_le_mul_of_nonneg_left (hmass j) hδ.le).trans hδC
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (tsum_nonneg fun q => mul_nonneg (hw q) (hc j q))]
  linarith only [hjmass,hj,htail]

/-- Inverse Euclidean length of a transverse lattice label. At the zero
label the definition is zero, leaving that shell term to be counted separately. -/
def transverseReciprocalWeight (q : TransverseIndex) : ℝ :=
  (transverseEdgeLength (fun i => (q i : ℝ)))⁻¹

theorem transverseReciprocalWeight_zero : transverseReciprocalWeight 0 = 0 := by
  simp [transverseReciprocalWeight,transverseEdgeLength]

theorem transverseReciprocalWeight_nonneg (q : TransverseIndex) : 0 ≤ transverseReciprocalWeight q :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

private theorem abs_transverseMode_le_length (q : TransverseIndex) (i : Fin 2) :
    |(q i : ℝ)| ≤ transverseEdgeLength (fun j => (q j : ℝ)) := by
  unfold transverseEdgeLength
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs,Real.sq_sqrt (by positivity)]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg (q 1 : ℝ))
  · exact le_add_of_nonneg_left (sq_nonneg (q 0 : ℝ))

/-- The reciprocal weight is at most `δ` outside a finite integer cube. -/
theorem transverseReciprocalWeight_small_off_finite (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Finset TransverseIndex, ∀ q ∉ S, transverseReciprocalWeight q ≤ δ := by
  obtain ⟨N,hN⟩ := exists_nat_ge δ⁻¹
  refine ⟨Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) (N : ℤ)), fun q hq => ?_⟩
  have hex : ∃ i, ¬ |q i| ≤ (N : ℤ) := by
    by_contra! hbox
    exact hq (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp (hbox i)))
  obtain ⟨i,hi⟩ := hex
  have hicoe : (N : ℝ) ≤ |(q i : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (lt_of_not_ge hi).le
  have hlo := hN.trans (hicoe.trans (abs_transverseMode_le_length q i))
  simpa only [transverseReciprocalWeight,inv_inv] using inv_anti₀ (inv_pos.mpr hδ) hlo

/-- The nonzero transverse displacement contribution to the Class 39
average tends to zero from coefficientwise convergence and Parseval mass. -/
theorem tendsto_transverseReciprocal_weighted_tsum_of_uniform_mass {κ : Type*}
    (l : Filter κ) (c : κ → TransverseIndex → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ j q, 0 ≤ c j q) (hcs : ∀ j, Summable (c j))
    (hmass : ∀ j, (∑' q, c j q) ≤ C)
    (hpoint : ∀ q, Tendsto (fun j => c j q) l (𝓝 0)) :
    Tendsto (fun j => ∑' q, transverseReciprocalWeight q*c j q) l (𝓝 0) :=
  tendsto_weighted_tsum_of_uniform_mass l c transverseReciprocalWeight hC hc
    transverseReciprocalWeight_nonneg hcs hmass hpoint transverseReciprocalWeight_small_off_finite

/-- Fixed shell-radius factors and the separate zero-displacement coefficient
preserve the convergence of the full average bound. -/
theorem tendsto_transverseReciprocal_average_bound_of_uniform_mass {κ : Type*}
    (l : Filter κ) (c : κ → TransverseIndex → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ j q, 0 ≤ c j q) (hcs : ∀ j, Summable (c j))
    (hmass : ∀ j, (∑' q, c j q) ≤ C)
    (hpoint : ∀ q, Tendsto (fun j => c j q) l (𝓝 0)) (L₀ L₁ : ℝ) :
    Tendsto (fun j => L₀*c j 0+L₁*(∑' q, transverseReciprocalWeight q*c j q)) l (𝓝 0) := by
  simpa only [mul_zero,add_zero] using
    (tendsto_const_nhds.mul (hpoint 0)).add (tendsto_const_nhds.mul
      (tendsto_transverseReciprocal_weighted_tsum_of_uniform_mass l c hC hc hcs hmass hpoint))

/-- Parseval gives the exact unweighted coefficient mass of a finite matrix
of physical transverse multipliers. -/
theorem transverseFourierMatrix_mass_hasSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → κ → TransverseL2) :
    HasSum (fun q : TransverseIndex => ∑ i, ∑ j, ‖mFourierCoeff (u i j) q‖^2)
      (∑ i, ∑ j, ‖u i j‖^2) := by
  apply hasSum_sum
  intro i _
  apply hasSum_sum
  intro j _
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,mFourierBasis_repr,LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((mFourierBasis (d := Fin 2)).repr (u i j))

/-- An average bounded by the Class 39 coefficient expression becomes
small with the same index cutoff for every energy or auxiliary parameter. -/
theorem eventually_uniform_small_of_transverseReciprocal_average_bound {κ X : Type*}
    (l : Filter κ) (c : κ → TransverseIndex → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ j q, 0 ≤ c j q) (hcs : ∀ j, Summable (c j))
    (hmass : ∀ j, (∑' q, c j q) ≤ C)
    (hpoint : ∀ q, Tendsto (fun j => c j q) l (𝓝 0)) (L₀ L₁ : ℝ)
    (avg : κ → X → ℝ)
    (havg : ∀ j e, avg j e ≤ L₀*c j 0+L₁*(∑' q, transverseReciprocalWeight q*c j q))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ e, avg j e < ε := by
  have h := tendsto_transverseReciprocal_average_bound_of_uniform_mass l c hC hc hcs hmass hpoint L₀ L₁
  filter_upwards [h.eventually (Iio_mem_nhds hε)] with j hj
  intro e
  exact (havg j e).trans_lt hj

end PeriodicAcoustic.Class39
