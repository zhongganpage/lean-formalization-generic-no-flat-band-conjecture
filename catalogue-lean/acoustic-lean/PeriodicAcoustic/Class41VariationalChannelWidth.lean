import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds on the unfolded bad-channel width from variational trial
counts. No measurability of individual level enumerations is needed. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace PeriodicAcoustic.Class41

private theorem abs_sq_sub_factor_of_same_sign {q r : ℝ} (h : 0 ≤ q*r) :
    |q^2-r^2| = |q-r| * (|q|+|r|) := by
  rw [show q^2-r^2 = (q-r)*(q+r) by ring,abs_mul]
  congr 1
  rcases mul_nonneg_iff.mp h with ⟨hq,hr⟩ | ⟨hq,hr⟩
  · rw [abs_of_nonneg hq,abs_of_nonneg hr,abs_of_nonneg (add_nonneg hq hr)]
  · rw [abs_of_nonpos hq,abs_of_nonpos hr,abs_of_nonpos (add_nonpos hq hr),neg_add]

/-- Every index between the strict and closed trial counts occupies
at most the declared width. The dangerous interval has fixed sign and
all its momenta have absolute value at least (d). -/
theorem volume_variationalChannelWindow_le
    (J : Set ℝ) (lower upper : ℝ → ℕ) (lo hi : ℕ)
    {a d L : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hSameSign : ∀ q ∈ J, ∀ r ∈ J, 0 ≤ q*r) (hAway : ∀ q ∈ J, d ≤ |q|)
    (hCenter : ∀ q ∈ J, lo ≤ lower q ∧ upper q ≤ hi)
    (hRise : ∀ q ∈ J, ∀ r ∈ J, 2*L < a*(r^2-q^2) → upper r ≤ lower q) :
    volume {q : ℝ | q ∈ J ∧ lower q < upper q} ≤
      ENNReal.ofReal (((hi-lo:ℕ):ℝ)*(L/(a*d))) := by
  let S (i : ℕ) : Set ℝ := {q ∈ J | lower q ≤ i ∧ i < upper q}
  have hS (i : ℕ) : volume (S i) ≤ ENNReal.ofReal (L/(a*d)) := by
    refine (Real.volume_le_diam (S i)).trans (Metric.ediam_le_iff.mpr ?_)
    rintro q ⟨hqJ,hqlo,hqhi⟩ r ⟨hrJ,hrlo,hrhi⟩
    have hSqr : a*|q^2-r^2| ≤ 2*L := by
      rcases le_total (q^2) (r^2) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        by_contra! hn
        have h' := hRise q hqJ r hrJ (by linarith only [hn])
        omega
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        by_contra! hn
        have h' := hRise r hrJ q hqJ hn
        omega
    rw [abs_sq_sub_factor_of_same_sign (hSameSign q hqJ r hrJ)] at hSqr
    have hSum := mul_le_mul_of_nonneg_left
      (add_le_add (hAway q hqJ) (hAway r hrJ)) (abs_nonneg (q-r))
    have hBound : |q-r| ≤ L/(a*d) := by
      apply (le_div_iff₀ (mul_pos ha hd)).mpr
      nlinarith only [hSqr,mul_le_mul_of_nonneg_left hSum ha.le]
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal hBound
  let ranges := Finset.Ico lo hi
  have hCover : {q : ℝ | q ∈ J ∧ lower q < upper q} ⊆ ⋃ i ∈ ranges, S i := by
    rintro q ⟨hq,hbad⟩
    have h := hCenter q hq
    exact mem_iUnion₂.mpr ⟨lower q,Finset.mem_Ico.mpr ⟨h.1,hbad.trans_le h.2⟩,hq,le_rfl,hbad⟩
  calc
    _ ≤ volume (⋃ i ∈ ranges, S i) := measure_mono hCover
    _ ≤ ∑ i ∈ ranges, volume (S i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ ranges, ENNReal.ofReal (L/(a*d)) := Finset.sum_le_sum fun i _ => hS i
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,ranges,Nat.card_Ico,ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]

/-- Folding a bad set into a fundamental phase interval does not increase
its outer measure. A measurable hull lets the bad set be arbitrary. -/
theorem volume_unfoldedChannelSet_le (p : ℝ) (hp : 0 < p) (S : Set ℝ) :
    volume {b ∈ Ico 0 p | ∃ n : ℤ, b + (n : ℝ)*p ∈ S} ≤ volume S := by
  let H := toMeasurable volume S
  let T (n : ℤ) := H ∩ Ico ((n : ℝ)*p) (((n : ℝ)+1)*p)
  let U (n : ℤ) := (fun b : ℝ => b + (n : ℝ)*p) ⁻¹' T n
  have hSep (n m : ℤ) (h : n < m) : Disjoint (T n) (T m) := by
    have hnm : (n : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
    have hm := mul_le_mul_of_nonneg_right hnm hp.le
    exact Set.disjoint_left.mpr (fun _ hx hy => (hx.2.2.trans_le hm).not_ge hy.2.1)
  have hPair : Pairwise (Function.onFun Disjoint T) := by
    intro n m h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact hSep n m hlt
    · exact (hSep m n hgt).symm
  have hMeas (n : ℤ) : MeasurableSet (T n) := (measurableSet_toMeasurable _ _).inter measurableSet_Ico
  have hCover : {b ∈ Ico 0 p | ∃ n : ℤ, b + (n : ℝ)*p ∈ S} ⊆ ⋃ n, U n := by
    rintro b ⟨hb, n, hn⟩
    refine mem_iUnion.mpr ⟨n, subset_toMeasurable _ _ hn, ?_, ?_⟩
    · linarith only [hb.1]
    · rw [add_mul, one_mul]
      linarith only [hb.2]
  calc
    _ ≤ volume (⋃ n, U n) := measure_mono hCover
    _ ≤ ∑' n, volume (U n) := measure_iUnion_le _
    _ = ∑' n, volume (T n) := tsum_congr fun n => measure_preimage_add_right _ _ _
    _ = volume (⋃ n, T n) := (measure_iUnion hPair hMeas).symm
    _ ≤ volume H := measure_mono (iUnion_subset fun _ => inter_subset_left)
    _ = volume S := measure_toMeasurable S

/-- A finite family of bad unfolded channel sets with total length
less than one phase period admits a common good phase. -/
theorem exists_phase_avoiding_finite_unfoldedChannelSets {ι : Type*}
    (I : Finset ι) (p : ℝ) (hp : 0 < p) (S : ι → Set ℝ)
    (hSize : (∑ i ∈ I, volume (S i)) < ENNReal.ofReal p) :
    ∃ b ∈ Ico 0 p, ∀ i ∈ I, ∀ n : ℤ, b+(n : ℝ)*p ∉ S i := by
  let T (i : ι) := {b ∈ Ico 0 p | ∃ n : ℤ, b+(n : ℝ)*p ∈ S i}
  have hT : volume (⋃ i ∈ I, T i) < volume (Ico 0 p) := by
    rw [Real.volume_Ico, sub_zero]
    exact ((measure_biUnion_finset_le I T).trans <|
      Finset.sum_le_sum fun i _ => volume_unfoldedChannelSet_le p hp (S i)).trans_lt hSize
  have hNot : ¬ Ico 0 p ⊆ ⋃ i ∈ I, T i := fun h => hT.not_ge (measure_mono h)
  obtain ⟨b, hb, hb'⟩ := not_subset.mp hNot
  exact ⟨b, hb, fun i hi n hn => hb' (mem_iUnion₂.mpr ⟨i, hi, hb, n, hn⟩)⟩

end PeriodicAcoustic.Class41
