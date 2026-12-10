import PeriodicAcoustic.Class201CompactMixedPanel
import PeriodicAcoustic.ResolventIncrementGenericity

/-! Exhaust bounded mixed collision windows to obtain the source
all-energy countability statement for each fixed base. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENat BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Once one starting scale is coercive, all comparisons at larger
scales have only countably many parameters with a common energy. -/
theorem class201_mixed_panelCollisions_countable_above
    {ι : Type*} [Fintype ι] (j₀ : ι) (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hAs : ∀ x i l, A x i l = A x l i) (hBs : ∀ x i l, B x i l = B x l i)
    (hPSD : RealElliptic B 0) (W V : CellL2 →L[ℂ] CellL2)
    (hWs : IsSelfAdjoint W) (hVs : IsSelfAdjoint V) (hV : ComplexCoercive V 0)
    (k : ι → Phase) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (R : ∀ j, IncrementGraphResolventWithPotential B V (k j) b₀)
    (hsep : MixedIncrementPanelSeparates R) {a t : ℝ} (ha : 0 < a)
    (hEll : RealElliptic (affineField A B t) a) :
    {s ∈ Ioi t | ∃ E, ∀ j, PresentWithPotential (affineField A B s) (W+(s : ℂ) • V) (k j) E}.Countable := by
  obtain ⟨M,hAM⟩ := hA.bound
  obtain ⟨D,hBD⟩ := hB.bound
  let J (n : ℕ) := Icc (t+1/((n : ℝ)+1)) (t+(n : ℝ)+1)
  let S (n : ℕ) := {s ∈ J n | ∃ E ∈ Iic (n : ℝ),
    ∀ j, PresentWithPotential (affineField A B s) (W+(s : ℂ) • V) (k j) E}
  have hJ (n : ℕ) : J n ⊆ Ioi t := fun s hs =>
    (lt_add_of_pos_right _ (by positivity : 0 < 1/((n : ℝ)+1))).trans_le hs.1
  have hS (n : ℕ) : (S n).Countable := by
    obtain ⟨N,hN,_⟩ := class201_uniform_mixed_count_and_clearance_on_admissible_compact
      j₀ B hB hBs hPSD V hVs hV k hb₀ R hsep (le_max_right D 0)
      (fun i l => (hBD i l).mono fun _ hx => hx.trans (le_max_left D 0))
      ha (le_max_right M 0) (norm_nonneg W)
      (J n) (Iic (n : ℝ)) isCompact_Icc (hJ n) Subset.rfl
    have hcount := hN A hA W hAs hEll
      (fun i l => (hAM i l).mono fun _ hx => hx.trans (le_max_left M 0)) hWs le_rfl
    exact (encard_lt_top_iff.mp (hcount.trans_lt (WithTop.coe_lt_top N))).countable
  apply (countable_iUnion hS).mono
  rintro s ⟨hs,E,hE⟩
  have hst : 0 < s-t := sub_pos.mpr hs
  obtain ⟨n,hn⟩ := exists_nat_gt (max E (max (s-t) (1/(s-t))))
  have hnE : E ≤ (n : ℝ) := ((le_max_left _ _).trans hn.le)
  have hnS : s-t ≤ (n : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hn.le
  have hnI : 1/(s-t) ≤ (n : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hn.le
  have hnΔ : 1 ≤ (s-t)*((n : ℝ)+1) := by
    have q := (div_le_iff₀ hst).mp hnI
    rw [mul_comm] at q
    exact q.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hst.le)
  have hs₀ : t+1/((n : ℝ)+1) ≤ s := by
    have h := (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr hnΔ
    linarith only [h]
  exact mem_iUnion.mpr ⟨n,⟨⟨hs₀,by linarith only [hnS]⟩,E,hnE,hE⟩⟩

/-- The full real admissibility region is covered by earlier rational
coercive anchors. Taking the countable union leaves only countably many
scales with any common energy. -/
theorem class201_mixed_panelCollisions_countable
    {ι : Type*} [Fintype ι] (j₀ : ι) (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hAs : ∀ x i l, A x i l = A x l i) (hBs : ∀ x i l, B x i l = B x l i)
    (hPSD : RealElliptic B 0) {D : ℝ} (hD : 0 ≤ D)
    (hDb : ∀ x (v : Phase), |∑ i, ∑ j, B x i j*(v i*v j)| ≤ D * (∑ i, v i^2))
    (W V : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W) (hVs : IsSelfAdjoint V)
    (hV : ComplexCoercive V 0) (k : ι → Phase) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (R : ∀ j, IncrementGraphResolventWithPotential B V (k j) b₀)
    (hsep : MixedIncrementPanelSeparates R) :
    {s ∈ incrementEllipticityDomain A B | ∃ E,
      ∀ j, PresentWithPotential (affineField A B s) (W+(s : ℂ) • V) (k j) E}.Countable := by
  let J := incrementEllipticityDomain A B
  let Q (q : ℚ) := {s : ℝ | (q : ℝ) ∈ J ∧ (q : ℝ) < s ∧ ∃ E,
    ∀ j, PresentWithPotential (affineField A B s) (W+(s : ℂ) • V) (k j) E}
  have hQ (q : ℚ) : (Q q).Countable := by
    by_cases hq : (q : ℝ) ∈ J
    · obtain ⟨a,ha,hEll⟩ := show ∃ a > 0, RealElliptic (affineField A B q) a from hq
      apply (class201_mixed_panelCollisions_countable_above j₀ A B hA hB hAs hBs hPSD
        W V hWs hVs hV k hb₀ R hsep ha hEll).mono
      rintro s ⟨_,hs,E,hE⟩
      exact ⟨hs,E,hE⟩
    · have hq' : Q q = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => hq h.1
      rw [hq']
      exact countable_empty
  apply (countable_iUnion hQ).mono
  rintro s ⟨hs,E,hE⟩
  obtain ⟨l,u,hlu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((incrementEllipticityDomain_isOpen A B hD hDb).mem_nhds hs)
  obtain ⟨q,hql,hqs⟩ := exists_rat_btwn hlu.1
  have hq : (q : ℝ) ∈ J := hsub ⟨hql,hqs.trans hlu.2⟩
  exact mem_iUnion.mpr ⟨q,hq,hqs,E,hE⟩

end PeriodicAcoustic
