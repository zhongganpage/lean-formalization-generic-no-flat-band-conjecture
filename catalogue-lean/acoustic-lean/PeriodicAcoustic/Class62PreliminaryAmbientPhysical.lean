import PeriodicAcoustic.Class62PreliminaryAmbientEdgeQuadratic
import PeriodicAcoustic.Class62PreliminaryAmbientGlobalCertificate
import PeriodicAcoustic.Class62HorizontalDetuning

/-! The finite crossing sums of the original physical form are
dominated by the global preliminary weighted comparison. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class62

open Class59 Class65
open private listSum_toList_low from PeriodicAcoustic.Class62FullLowPhysical
open private lowEntry_cast_eq weightedLowList_tsum from PeriodicAcoustic.Class62FullLowMatrix

private def preliminaryTruncatedDirected (S : Finset (Fin 4 × ℤ)) : List LowDirectedPlacement :=
  S.toList.flatMap (fun a => preliminaryDirectedCrossing (highLaurentTop a.1) a.2)

private theorem preliminaryTruncatedEntry_eq (S : Finset (Fin 4 × ℤ)) (p q : DetuningRow) :
    lowPlacementEntry (preliminaryTruncatedDirected S) p q =
      ∑ a ∈ S, preliminaryCrossingNatEntry (highLaurentTop a.1) a.2 p q := by
  unfold preliminaryTruncatedDirected lowPlacementEntry
  rw [listSum_flatMap_low, listSum_toList_low]
  apply Finset.sum_congr rfl
  intro a _
  exact preliminaryCrossingNatEntry_eq_directed (highLaurentTop a.1) a.2 p q

private theorem preliminaryTruncatedEntry_le (S : Finset (Fin 4 × ℤ)) (p q : DetuningRow) :
    lowPlacementEntry (preliminaryTruncatedDirected S) p q ≤ preliminaryAmbientNatEntry p q := by
  let G : Finset (Fin 4 × ℤ) := (Finset.univ : Finset (Fin 4)) ×ˢ preliminaryLayerKeys p
  let F (a : Fin 4 × ℤ) := preliminaryCrossingNatEntry (highLaurentTop a.1) a.2 p q
  rw [preliminaryTruncatedEntry_eq]
  change (∑ a ∈ S, F a) ≤ preliminaryAmbientNatEntry p q
  have hAmbient : preliminaryAmbientNatEntry p q = ∑ a ∈ G, F a := by
    rw [show (∑ a ∈ G, F a) = ∑ n : Fin 4, ∑ r ∈ preliminaryLayerKeys p, F (n,r) by
      unfold G
      rw [Finset.sum_product]]
    rfl
  rw [hAmbient]
  calc
    _ = ∑ a ∈ S ∩ G, F a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left ?_
      intro a ha hOut
      apply preliminaryCrossingNatEntry_zero_of_outside _ _ _ _ (highLaurentTop_mem a.1)
      intro hr
      exact hOut (Finset.mem_inter.mpr ⟨ha,Finset.mem_product.mpr ⟨Finset.mem_univ _,hr⟩⟩)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => by omega)

private theorem preliminaryPlacementQuadratic_eq_tsum (L : List LowDirectedPlacement)
    (z : DetuningRow → ℝ) :
    (L.map (preliminaryQuadraticTerm z)).sum =
      ∑' pq : DetuningRow × DetuningRow,
        (lowPlacementEntry L pq.1 pq.2 : ℝ)/100000000*z pq.1*z pq.2 := by
  calc
    _ = (L.map fun t => ((t.2.2 : ℝ)/100000000)*(z t.1*z t.2.1)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      unfold preliminaryQuadraticTerm
      rw [mul_assoc]
    _ = _ := by
      rw [← weightedLowList_tsum L (fun t => (t.1,t.2.1)) (fun pq => z pq.1*z pq.2)]
      apply tsum_congr
      rintro ⟨p,q⟩
      simp only [lowEntry_cast_eq, mul_assoc]

private theorem preliminaryTruncatedQuadratic_le (S : Finset (Fin 4 × ℤ)) (z : DetuningRow → ℝ)
    (hz : ∀ p, 0 ≤ z p)
    (hSum : Summable (fun pq : DetuningRow × DetuningRow =>
      preliminaryAmbientEntry pq.1 pq.2*z pq.1*z pq.2)) :
    ((preliminaryTruncatedDirected S).map (preliminaryQuadraticTerm z)).sum ≤
      ∑' pq : DetuningRow × DetuningRow, preliminaryAmbientEntry pq.1 pq.2*z pq.1*z pq.2 := by
  rw [preliminaryPlacementQuadratic_eq_tsum]
  have hFinite : Function.HasFiniteSupport (fun pq : DetuningRow × DetuningRow =>
      (lowPlacementEntry (preliminaryTruncatedDirected S) pq.1 pq.2 : ℝ)/100000000*z pq.1*z pq.2) := by
    apply (lowPlacementEntry_pair_finite (preliminaryTruncatedDirected S)).subset
    intro pq h hz0
    change lowPlacementEntry (preliminaryTruncatedDirected S) pq.1 pq.2 = 0 at hz0
    exact h (by simp [hz0])
  apply Summable.tsum_le_tsum _ (summable_of_hasFiniteSupport hFinite) hSum
  intro pq
  have hNat := preliminaryTruncatedEntry_le S pq.1 pq.2
  have hReal : (lowPlacementEntry (preliminaryTruncatedDirected S) pq.1 pq.2 : ℝ) ≤
      preliminaryAmbientNatEntry pq.1 pq.2 := by exact_mod_cast hNat
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hReal (by norm_num)) (hz pq.1)) (hz pq.2)

private theorem preliminaryNegPairing_eq_tsum (u : formGraph 0) :
    -secondCenterPairing u =
      ∑' r : ℤ, ∑ a : Fin 4, (-2 : ℝ)*
        (horizontalSecondCenterPairing (formGraphValue 0 u) (highLaurentTop a) r).re := by
  let f := formGraphValue 0 u
  let H (a : Fin 4) (r : ℤ) := (horizontalSecondCenterPairing f (highLaurentTop a) r).re
  have hH (a : Fin 4) : Summable (H a) :=
    summable_horizontalSecondCenterPairing_re f (highLaurentTop a)
  have hEq :
      secondCenterPairing u = 2*(∑' r : ℤ, ∑ a : Fin 4, H a r) := by
    rw [secondCenterPairing_eq_sum_vertical_real]
    congr 1
    have hTop : (Finset.univ : Finset (Fin 4)).image highLaurentTop =
        ({-1,0,1,2} : Finset ℤ) := by decide +kernel
    rw [← hTop, Finset.sum_image]
    · rw [Summable.tsum_finsetSum (fun a _ => hH a)]
    · intro a _ b _ he
      apply Fin.ext
      unfold highLaurentTop at he
      omega
  rw [hEq, ← neg_mul, ← tsum_mul_left]
  apply tsum_congr
  intro r
  simp only [H, f, Finset.mul_sum]

theorem preliminaryPhysical_le_ambient {e θ : ℝ}
    (hθ : HorizontalSquaresAvoid e 368 12 θ)
    (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase θ) u = 0)
    (hSum : Summable (fun pq : DetuningRow × DetuningRow =>
      preliminaryAmbientEntry pq.1 pq.2*horizontalRowNorm (formGraphValue 0 u) pq.1*
        horizontalRowNorm (formGraphValue 0 u) pq.2)) :
    -secondCenterPairing u ≤ ∑' pq : DetuningRow × DetuningRow,
      preliminaryAmbientEntry pq.1 pq.2*horizontalRowNorm (formGraphValue 0 u) pq.1*
        horizontalRowNorm (formGraphValue 0 u) pq.2 := by
  let f := formGraphValue 0 u
  let z := horizontalRowNorm f
  rw [preliminaryNegPairing_eq_tsum]
  have hF : Summable (fun r : ℤ => ∑ a : Fin 4, (-2 : ℝ)*
      (horizontalSecondCenterPairing f (highLaurentTop a) r).re) :=
    summable_sum (fun a _ => (summable_horizontalSecondCenterPairing_re f (highLaurentTop a)).mul_left (-2))
  apply hF.tsum_le_of_sum_le
  intro T
  let S : Finset (Fin 4 × ℤ) := (Finset.univ : Finset (Fin 4)) ×ˢ T
  refine le_trans ?_ (preliminaryTruncatedQuadratic_le S z (horizontalRowNorm_nonneg f) hSum)
  unfold preliminaryTruncatedDirected
  rw [listSum_flatMap_low, listSum_toList_low]
  change (∑ r ∈ T, ∑ a : Fin 4, (-2 : ℝ)*
    (horizontalSecondCenterPairing f (highLaurentTop a) r).re) ≤
      ∑ a ∈ S, ((preliminaryDirectedCrossing (highLaurentTop a.1) a.2).map
        (preliminaryQuadraticTerm z)).sum
  rw [Finset.sum_comm]
  unfold S
  rw [Finset.sum_product]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro r _
  exact preliminaryCrossing_physical_le hθ u hu (highLaurentTop a) r (highLaurentTop_mem a)

theorem preliminary_physical_comparison_of_checked {e θ : ℝ}
    (hθ : HorizontalSquaresAvoid e 368 12 θ)
    (hc : checkPreliminaryWitness preliminaryRows preliminaryStoredWitness = true)
    (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase θ) u = 0) :
    -secondCenterPairing u ≤ (997555/1000000 : ℝ)*signedCorePhysical (formGraphValue 0 u) := by
  let f := formGraphValue 0 u
  let w (p : DetuningRow) : ℝ := preliminaryGlobalWitness p
  have hw (p : DetuningRow) : 0 < w p := by
    change 0 < (preliminaryGlobalWitness p : ℝ)
    exact_mod_cast preliminaryGlobalWitness_pos p
  obtain ⟨hS,hQ⟩ := summable_weighted_row_quadratic preliminaryAmbientEntry w
    (horizontalRowNorm f) fullSignedRowWeight (997555/1000000 : ℝ)
    preliminaryAmbientEntry_nonneg preliminaryAmbientEntry_symm hw (horizontalRowNorm_nonneg f)
    (fun p => mul_nonneg (by norm_num) (fullSignedRowWeight_nonneg p))
    (preliminaryAmbientEntry_row_summable w) (preliminaryAmbientEntry_global_bound hc)
    (summable_fullSignedRowMass f)
  rw [← signedCorePhysical_eq_fullSignedRows] at hQ
  exact (preliminaryPhysical_le_ambient hθ u hu hS).trans hQ

#print axioms preliminaryPhysical_le_ambient
#print axioms preliminary_physical_comparison_of_checked

end PeriodicAcoustic.Class62
