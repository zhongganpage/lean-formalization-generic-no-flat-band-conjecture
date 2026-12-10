import PeriodicAcoustic.CoupledColumns
import PeriodicAcoustic.FiniteResidualBound
import PeriodicAcoustic.LowModeMass
import PeriodicAcoustic.ScaledEntries
import PeriodicAcoustic.TrigWindow

/-! A finite residual certifies omission from the entire weak Bloch fibre.
The test uses a Frobenius bound and explicitly includes the outgoing rows. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Include all displaced trial rows and the target diagonal. -/
def TrigTensor.residualRows (A : TrigTensor) (Y F : Finset Index) : Finset Index :=
  Y ∪ F.biUnion A.outgoing

theorem TrigTensor.shifted_entry_scaled (A : TrigTensor) (q : Phase) (s : ℝ) (m n : Index) :
    A.blochEntry (physicalPhase q) m n -
      (if m = n then ((4 * Real.pi ^ 2 * s : ℝ) : ℂ) else 0) =
    ((4 * Real.pi ^ 2 : ℝ) : ℂ) *
      (A.normalizedEntry q m n - (if m = n then (s : ℂ) else 0)) := by
  unfold TrigTensor.blochEntry
  rw [A.physical_entry_eq_scaled]
  split_ifs <;> push_cast <;> ring

private theorem normalized_column_eq_zero (A : TrigTensor) (q : Phase) (s : ℝ)
    (u : FormVector (physicalPhase q))
    (hw : ∀ v, weakForm A.field v u = (↑(4 * Real.pi ^ 2 * s : ℝ) : ℂ) *
      inner ℂ v.val u.val)
    (T : Finset Index) (j : Index) (hT : A.outgoing j ⊆ T) :
    ∑ m ∈ T, conj (A.normalizedEntry q m j - (if m = j then (s : ℂ) else 0)) *
      mFourierCoeff u.val m = 0 := by
  have hscale : ((4 * Real.pi ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (4 * Real.pi ^ 2 : ℝ) ≠ 0 by positivity)
  have hcol := weak_eigen_outgoing A (physicalPhase q) (4 * Real.pi ^ 2 * s) u hw j
  simp_rw [A.shifted_entry_scaled, map_mul, mul_assoc, ← Finset.mul_sum] at hcol
  have hz := (mul_eq_zero.mp hcol).resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr hscale)
  rw [← Finset.sum_subset hT (f := fun m =>
    conj (A.normalizedEntry q m j - (if m = j then (s : ℂ) else 0)) *
      mFourierCoeff u.val m)]
  · exact hz
  · intro m _ hm
    have hzero := shifted_blochEntry_zero_outside A (physicalPhase q) (4 * Real.pi ^ 2 * s) hm
    rw [A.shifted_entry_scaled] at hzero
    rw [(mul_eq_zero.mp hzero).resolve_left hscale, map_zero, zero_mul]

private theorem residual_coefficients (A : TrigTensor) (q : Phase) (s : ℝ)
    (u : FormVector (physicalPhase q))
    (hw : ∀ v, weakForm A.field v u = (↑(4 * Real.pi ^ 2 * s : ℝ) : ℂ) *
      inner ℂ v.val u.val)
    (Y F T : Finset Index) (U : Index → Index → ℂ) (hT : A.residualRows Y F ⊆ T) :
    ∀ n ∈ Y, mFourierCoeff u.val n =
      -(∑ m ∈ T, conj (A.residual q s F U m n) * mFourierCoeff u.val m) := by
  classical
  let c := mFourierCoeff u.val
  intro n hn
  have hnT : n ∈ T := hT (Finset.mem_union_left _ hn)
  have hcols j (hj : j ∈ F) :=
    normalized_column_eq_zero A q s u hw T j
      (fun m hm => hT (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hm⟩)))
  have hmain :
      ∑ m ∈ T, conj (∑ j ∈ F,
        (A.normalizedEntry q m j - (if m = j then (s : ℂ) else 0)) * U j n) * c m = 0 := by
    simp_rw [map_sum, Finset.sum_mul, map_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    calc
      _ = conj (U j n) * (∑ m ∈ T,
          conj (A.normalizedEntry q m j - (if m = j then (s : ℂ) else 0)) * c m) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      _ = 0 := by rw [hcols j hj, mul_zero]
  unfold TrigTensor.residual
  simp only [map_sub, sub_mul] at hmain ⊢
  rw [Finset.sum_sub_distrib, hmain, zero_sub, neg_neg]
  simp [apply_ite, ite_mul, hnT]

/-- An upper bound `r` for the squared norm of the finite residual's adjoint
rules out the prescribed energy when it satisfies the strict mass test. -/
theorem TrigTensor.omitted_of_residual_bound (A : TrigTensor) (q : Phase) (s a : ℝ) (K : ℕ)
    (F T : Finset Index) (U : Index → Index → ℂ)
    (ha : 0 < a) (hell : RealElliptic A.field a) (hq : ∀ j, |q j| ≤ 1 / 2)
    (hT : A.residualRows (modeCube K) F ⊆ T)
    {r : ℝ} (hr₀ : 0 ≤ r)
    (hcontrol : ∀ c : Index → ℂ,
      (∑ n ∈ modeCube K, ‖∑ m ∈ T, conj (A.residual q s F U m n) * c m‖ ^ 2) ≤
        r * (∑ m ∈ T, ‖c m‖ ^ 2))
    (hstrict : s < a * ((K : ℝ) + 1 / 2) ^ 2 * (1 - r)) :
    ¬ Present A.field (physicalPhase q) (4 * Real.pi ^ 2 * s) := by
  rintro ⟨u, hu, hw⟩
  let M := mass (mFourierCoeff u.val)
  let L := ∑ n ∈ modeCube K, ‖mFourierCoeff u.val n‖ ^ 2
  let w := ((K : ℝ) + 1 / 2) ^ 2
  have hp := Real.pi_pos
  have hM : 0 < M := by dsimp [M]; rw [mass_eq_norm]; positivity
  have hzone : ∀ j, |physicalPhase q j| ≤ Real.pi := by
    intro j
    rw [physicalPhase, abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)]
    calc
      _ ≤ (2 * Real.pi) * (1/2) := mul_le_mul_of_nonneg_left (hq j) (by positivity)
      _ = _ := by ring
  have hfloor : ∀ n ∉ modeCube K, 4 * Real.pi ^ 2 * w ≤ modeWeight (physicalPhase q) n := by
    intro n hn
    convert outside_modeCube_floor K _ hzone n hn using 1
    dsimp [w]
    ring
  have hlow := weak_solution_low_mode_mass ha.le A.boundedField hell _ hfloor u hw
  change a * (4 * Real.pi ^ 2 * w) * (M - L) ≤ 4 * Real.pi ^ 2 * s * M at hlow
  have hscaled : a * w * (M - L) ≤ s * M := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * Real.pi ^ 2 by positivity)
    calc
      _ = a * (4 * Real.pi ^ 2 * w) * (M - L) := by ring
      _ ≤ 4 * Real.pi ^ 2 * s * M := hlow
      _ = _ := by ring
  have hmass : (∑ m ∈ T, ‖mFourierCoeff u.val m‖ ^ 2) ≤ M :=
    (hasSum_sq_mFourierCoeff u.val).summable.sum_le_tsum T (fun _ _ => sq_nonneg _)
  have hr : L ≤ r * M := by
    calc
      L = ∑ n ∈ modeCube K,
          ‖∑ m ∈ T, conj (A.residual q s F U m n) * mFourierCoeff u.val m‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro n hn
        conv_lhs => rw [residual_coefficients A q s u hw _ F T U hT n hn, norm_neg]
      _ ≤ _ := (hcontrol _).trans (mul_le_mul_of_nonneg_left hmass hr₀)
  have hcompare := mul_le_mul_of_nonneg_left (sub_le_sub_left hr M)
    (show 0 ≤ a * w by dsimp [w]; positivity)
  change s < a * w * (1 - r) at hstrict
  have hcontr := mul_lt_mul_of_pos_right hstrict hM
  have heq : a * w * (M - r * M) = a * w * (1 - r) * M := by ring
  rw [← heq] at hcontr
  exact (not_lt_of_ge (hcompare.trans hscaled)) hcontr

/-- The sum of the squares of every residual entry is a certified upper
bound on the squared operator norm. All outgoing rows must be covered. -/
theorem TrigTensor.omitted_of_residual (A : TrigTensor) (q : Phase) (s a : ℝ) (K : ℕ)
    (F T : Finset Index) (U : Index → Index → ℂ)
    (ha : 0 < a) (hell : RealElliptic A.field a) (hq : ∀ j, |q j| ≤ 1 / 2)
    (hT : A.residualRows (modeCube K) F ⊆ T)
    (hstrict : s < a * ((K : ℝ) + 1 / 2) ^ 2 *
      (1 - ∑ n ∈ modeCube K, ∑ m ∈ T, ‖A.residual q s F U m n‖ ^ 2)) :
    ¬ Present A.field (physicalPhase q) (4 * Real.pi ^ 2 * s) := by
  refine A.omitted_of_residual_bound q s a K F T U ha hell hq hT
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_ hstrict
  intro c
  have h := finite_residual_mass_bound (modeCube K) T
    (fun n => -(∑ m ∈ T, conj (A.residual q s F U m n) * c m)) c
    (A.residual q s F U) le_rfl (fun _ _ => rfl)
  simpa only [norm_neg] using h

end PeriodicAcoustic
