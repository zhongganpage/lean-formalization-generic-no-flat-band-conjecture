import Mathlib.Topology.Algebra.InfiniteSum.Real
import PeriodicAcoustic.Class59SignedComparison

/-! Passage from weighted symmetric row estimates to the full infinite
quadratic comparison in the Class 62 detuning argument. -/

namespace PeriodicAcoustic.Class62

/-- A nonnegative symmetric kernel satisfying a positive weighted row
bound has a summable dominated quadratic form on the full index lattice. -/
theorem summable_weighted_row_quadratic {ι : Type*}
    (R : ι → ι → ℝ) (x z G : ι → ℝ) (ρ : ℝ)
    (hR : ∀ i j, 0 ≤ R i j) (hSymm : ∀ i j, R i j = R j i)
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 ≤ z i) (hG : ∀ i, 0 ≤ ρ*G i)
    (hrowSum : ∀ i, Summable fun j => R i j*x j)
    (hrow : ∀ i, (∑' j, R i j*x j) ≤ ρ*G i*x i)
    (hdiag : Summable fun i => G i*z i^2) :
    (Summable fun p : ι × ι => R p.1 p.2*z p.1*z p.2) ∧
      (∑' p : ι × ι, R p.1 p.2*z p.1*z p.2) ≤ ρ*(∑' i, G i*z i^2) := by
  classical
  let f : ι × ι → ℝ := fun p => R p.1 p.2*z p.1*z p.2
  have hf (p : ι × ι) : 0 ≤ f p := mul_nonneg (mul_nonneg (hR _ _) (hz _)) (hz _)
  have hr (s : Finset ι) (i : ι) : (∑ j ∈ s, R i j*x j) ≤ ρ*G i*x i :=
    ((hrowSum i).sum_le_tsum s (fun j _ => mul_nonneg (hR i j) (hx j).le)).trans (hrow i)
  have hd : Summable fun i => ρ*(G i*z i^2) := hdiag.mul_left ρ
  have hS (s : Finset ι) :
      (∑ i ∈ s, ∑ j ∈ s, R i j*z i*z j) ≤ ρ*(∑' i, G i*z i^2) := by
    have hW := Class59.weighted_row_upper (ι := s) (fun (i j : s) => R i j)
      (fun i j => hR i j) (fun i j => hSymm i j) (fun i => x i) (fun i => z i) (fun i => hx i)
    change (∑ i : s, ∑ j : s, R i j*z i*z j) ≤
      ∑ i : s, ((∑ j : s, R i j*x j)/x i)*z i^2 at hW
    have hL (i : ι) : (∑ j : s, R i j*z i*z j) = ∑ j ∈ s, R i j*z i*z j :=
      Finset.sum_coe_sort s (fun j => R i j*z i*z j)
    have hU (i : ι) : (∑ j : s, R i j*x j) = ∑ j ∈ s, R i j*x j :=
      Finset.sum_coe_sort s (fun j => R i j*x j)
    simp only [hL, hU] at hW
    rw [Finset.sum_coe_sort s (fun i => ∑ j ∈ s, R i j*z i*z j),
      Finset.sum_coe_sort s (fun i => ((∑ j ∈ s, R i j*x j)/x i)*z i^2)] at hW
    calc
      _ ≤ ∑ i ∈ s, ((∑ j ∈ s, R i j*x j)/x i)*z i^2 := hW
      _ ≤ ∑ i ∈ s, (ρ*G i)*z i^2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right ((div_le_iff₀ (hx i)).mpr (hr s i)) (sq_nonneg _)
      _ ≤ _ := by
        have hds := hd.sum_le_tsum s (fun i _ => show 0 ≤ ρ*(G i*z i^2) by
          rw [← mul_assoc]
          exact mul_nonneg (hG i) (sq_nonneg _))
        rw [← tsum_mul_left]
        simpa only [← mul_assoc] using hds
  have hfin (t : Finset (ι × ι)) : (∑ p ∈ t, f p) ≤ ρ*(∑' i, G i*z i^2) := by
    let s : Finset ι := t.image Prod.fst ∪ t.image Prod.snd
    have ht : t ⊆ s ×ˢ s := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
    calc
      _ ≤ ∑ p ∈ s ×ˢ s, f p := Finset.sum_le_sum_of_subset_of_nonneg ht (fun p _ _ => hf p)
      _ ≤ _ := by rw [Finset.sum_product]; exact hS s
  exact ⟨summable_of_sum_le hf hfin, Real.tsum_le_of_sum_le hf hfin⟩

end PeriodicAcoustic.Class62
