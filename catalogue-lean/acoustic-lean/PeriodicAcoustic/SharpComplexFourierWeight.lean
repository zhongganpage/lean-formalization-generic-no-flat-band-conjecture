import PeriodicAcoustic.WeightedComplexExterior

/-! The specific Class 64 exterior weights are comparable to the graph
weights for every finite set retaining all nonpositive labels. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The sharp weight of the Fourier mode `n` at the energy ceiling `h`. -/
def sharpExteriorFourierWeight (a : ℝ) (k : Phase) (B h : ℝ) (n : Index) : ℝ :=
  a * modeWeight k n - B - h

private theorem modeWeight_add_upper (k b : Phase) (n : Index) :
    modeWeight (k + b) n ≤ 2 * (modeWeight k n + ∑ i, b i ^ 2) := by
  simp only [modeWeight, momentum, Pi.add_apply]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by rw [← add_assoc]; exact add_sq_le

private theorem exists_reference_mode_floor (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℕ, ∀ n ∉ modeCube K, M ≤ modeWeight 0 n := by
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.sqrt M)
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hp' := mul_le_mul_of_nonneg_right hp (show 0 ≤ (K : ℝ) + 1 / 2 by positivity)
  have hsqrt : Real.sqrt M ≤ 2 * Real.pi * ((K : ℝ) + 1 / 2) := by linarith
  refine ⟨K, fun n hn => le_trans ?_ (outside_modeCube_floor K 0 (by simp [Real.pi_nonneg]) n hn)⟩
  simpa only [Real.sq_sqrt hM] using
    (sq_le_sq₀ (Real.sqrt_nonneg M) (show 0 ≤ 2 * Real.pi * ((K : ℝ) + 1 / 2) by positivity)).mpr hsqrt

private theorem sharpWeight_le_reference {a : ℝ} (ha : 0 < a) (k : Phase) (B h : ℝ) (n : Index) :
    sharpExteriorFourierWeight a k B h n ≤
      (2 * a * (1 + ∑ i, k i ^ 2) + |B + h| + 1) * referenceFourierWeight n := by
  let q : ℝ := ∑ i, k i ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx := modeWeight_nonneg 0 n
  have hk : modeWeight k n ≤ 2 * (modeWeight 0 n + q) := by
    simpa only [zero_add] using modeWeight_add_upper 0 k n
  have hmul := mul_le_mul_of_nonneg_left hk ha.le
  have hpos : 0 ≤ 2 * a * q + |B + h| + 1 := by positivity
  have hprod := mul_nonneg hpos hx
  change a * modeWeight k n - B - h ≤ (2 * a * (1 + q) + |B + h| + 1) * (1 + modeWeight 0 n)
  nlinarith [neg_le_abs (B + h)]

private theorem reference_le_sharpWeight {a : ℝ} (ha : 0 < a) (k : Phase) (B h : ℝ) (n : Index)
    (hn : 4 * ((∑ i, k i ^ 2) + |B + h| / a + 1) ≤ modeWeight 0 n) :
    (a / 4) * referenceFourierWeight n ≤ sharpExteriorFourierWeight a k B h n := by
  let q : ℝ := ∑ i, k i ^ 2
  have hk : modeWeight 0 n ≤ 2 * (modeWeight k n + q) := by
    simpa only [add_neg_cancel, Pi.neg_apply, neg_sq] using modeWeight_add_upper k (-k) n
  have hk' : modeWeight 0 n / 2 - q ≤ modeWeight k n := by linarith
  have hmul := mul_le_mul_of_nonneg_left hk' ha.le
  have hprod := mul_le_mul_of_nonneg_left hn (show 0 ≤ a / 4 by positivity)
  have hdiv : a * (|B + h| / a) = |B + h| := by field_simp [ha.ne']
  change (a / 4) * (1 + modeWeight 0 n) ≤ a * modeWeight k n - B - h
  change (a / 4) * (4 * (q + |B + h| / a + 1)) ≤ (a / 4) * modeWeight 0 n at hprod
  nlinarith [le_abs_self (B + h)]

/-- Past one finite Fourier cube, the sharp weight is at least `a/4`
times the reference weight. In particular all nonpositive weights are retained. -/
theorem exists_cube_reference_le_sharpWeight {a : ℝ} (ha : 0 < a) (k : Phase) (B h : ℝ) :
    ∃ K : ℕ, ∀ n ∉ modeCube K,
      (a / 4) * referenceFourierWeight n ≤ sharpExteriorFourierWeight a k B h n := by
  let q : ℝ := ∑ i, k i ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨K, hK⟩ := exists_reference_mode_floor (4 * (q + |B + h| / a + 1)) (by positivity)
  exact ⟨K, fun n hn => reference_le_sharpWeight ha k B h n (hK n hn)⟩

/-- Any finite retained set containing every nonpositive weight gives
positive comparable weights on the exterior. The finitely many labels
before the asymptotic estimate are controlled by their minimum ratio. -/
theorem exists_comparable_sharpExteriorWeight {a : ℝ} (ha : 0 < a) (k : Phase) (B h : ℝ)
    (S : Finset Index) (hS : ∀ n ∉ S, 0 < sharpExteriorFourierWeight a k B h n) :
    ∃ W : ComparableFourierWeight, ∀ n ∉ S, W.weight n = sharpExteriorFourierWeight a k B h n := by
  classical
  obtain ⟨K, hK⟩ := exists_cube_reference_le_sharpWeight ha k B h
  let F := insert 0 (modeCube K)
  have hF : F.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let w (n : Index) := if n ∈ S then referenceFourierWeight n else sharpExteriorFourierWeight a k B h n
  have hw (n : Index) : 0 < w n := by
    by_cases hn : n ∈ S
    · simpa only [w, ite_eq_left hn] using referenceFourierWeight_pos n
    · simpa only [w, ite_eq_right hn] using hS n hn
  let r (n : Index) := w n / referenceFourierWeight n
  let m := F.inf' hF r
  have hm : 0 < m := by
    change 0 < F.inf' hF r
    rw [Finset.lt_inf'_iff]
    exact fun n _ => div_pos (hw n) (referenceFourierWeight_pos n)
  let lower := min 1 (min (a / 4) m)
  let upper := 2 * a * (1 + ∑ i, k i ^ 2) + |B + h| + 1
  have hq : 0 ≤ ∑ i, k i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hl₁ : lower ≤ 1 := min_le_left _ _
  have hl₂ : lower ≤ a / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hl₃ : lower ≤ m := (min_le_right _ _).trans (min_le_right _ _)
  have hu₁ : 1 ≤ upper := by
    dsimp [upper]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨⟨w, lower, upper, lt_min zero_lt_one (lt_min (by positivity) hm), zero_lt_one.trans_le hu₁,
    ?_, ?_⟩, fun n hn => ite_eq_right hn⟩
  · intro n
    by_cases hn : n ∈ S
    · simpa only [w, ite_eq_left hn, one_mul] using
        mul_le_mul_of_nonneg_right hl₁ (referenceFourierWeight_pos n).le
    · by_cases hnF : n ∈ F
      · apply (le_div_iff₀ (referenceFourierWeight_pos n)).mp
        exact hl₃.trans (Finset.inf'_le r hnF)
      · have hnK : n ∉ modeCube K := fun hn' => hnF (Finset.mem_insert_of_mem hn')
        rw [show w n = sharpExteriorFourierWeight a k B h n from ite_eq_right hn]
        exact (mul_le_mul_of_nonneg_right hl₂ (referenceFourierWeight_pos n).le).trans (hK n hnK)
  · intro n
    by_cases hn : n ∈ S
    · simpa only [w, ite_eq_left hn, one_mul] using
        mul_le_mul_of_nonneg_right hu₁ (referenceFourierWeight_pos n).le
    · simpa only [w, ite_eq_right hn, upper] using sharpWeight_le_reference ha k B h n

/-- The actual sharp exterior weights, for any cutoff retaining all
nonpositive labels, produce a normalized inverse with norm at most one. -/
theorem exists_sharpWeightedExterior_inverse (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) {a B E h : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (k b : Phase) (hB : ∀ x, imaginaryPhaseQuadratic A b x ≤ B) (hE : E ≤ h)
    (S : Finset Index) (hS : ∀ n ∉ S, 0 < sharpExteriorFourierWeight a k B h n) :
    ∃ W : ComparableFourierWeight, (∀ n ∉ S, W.weight n = sharpExteriorFourierWeight a k B h n) ∧
      ∃ D : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S,
        D.toContinuousLinearMap = weightedExteriorCompression W A hA E (phaseWithImaginaryPart k b) S ∧
          ‖D.symm.toContinuousLinearMap‖ ≤ 1 := by
  obtain ⟨W, hW⟩ := exists_comparable_sharpExteriorWeight ha k B h S hS
  exact ⟨W, hW, weightedExteriorCompression_inverse_bound W A hA hs hell k b hB hE S hW⟩

end PeriodicAcoustic
