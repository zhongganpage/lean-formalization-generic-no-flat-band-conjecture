import PeriodicAcoustic.AffineCollisionSet
import PeriodicAcoustic.CollisionGraphArc
import PeriodicAcoustic.PhysicalCollisionPersistence
import PeriodicAcoustic.ClusterEnergySpeed

/-! Countable common spectra along an affine elliptic interpolation with a
separated endpoint, proved without enumerating eigenbranches. -/

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace PeriodicAcoustic

private def realQuadraticAt (B : Field) (x : Cell) (v : Phase) : ℝ :=
  ∑ i, ∑ j, B x i j * (v i * v j)

private theorem affine_realQuadraticAt (A B : Field) (s : ℝ) (x : Cell) (v : Phase) :
    realQuadraticAt (affineField A B s) x v = realQuadraticAt A x v + s * realQuadraticAt B x v := by
  simp only [realQuadraticAt, affineField, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- A common entry bound controls the real quadratic form with the
dimension-three row-sum constant. -/
theorem quadratic_abs_le_of_entry_bound (B : Field) (b : ℝ) (hb : 0 ≤ b)
    (hB : ∀ x i j, |B x i j| ≤ b) (x : Cell) (v : Phase) :
    |∑ i, ∑ j, B x i j * (v i * v j)| ≤ (3 * b) * (∑ i, v i ^ 2) := by
  let N := ∑ i, |v i|
  have hN : N ^ 2 ≤ 3 * ∑ i, v i ^ 2 := by
    simpa only [N, one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 3 => (1 : ℝ)) (fun i => |v i|)
  calc
    _ ≤ ∑ i, ∑ j, |B x i j * (v i * v j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i, ∑ j, b * (|v i| * |v j|) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right (hB x i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = b * N ^ 2 := by
      simp only [← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, N, pow_two]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hN hb]

/-- A uniform pointwise bound on the coefficient of an affine perturbation
gives a two-sided admissible neighbourhood of every positive floor. -/
theorem eventually_affine_elliptic_of_pointwise_quadratic (A B : Field) (s a β : ℝ)
    (ha : 0 < a) (hβ : 0 ≤ β) (hell : RealElliptic (affineField A B s) a)
    (hbound : ∀ x (v : Phase), |∑ i, ∑ j, B x i j * (v i * v j)| ≤ β * (∑ i, v i ^ 2)) :
    ∀ᶠ t in 𝓝 s, RealElliptic (affineField A B t) (a/2) := by
  have hd : 0 < 2 * (β + 1) := by positivity
  have hnear := Metric.ball_mem_nhds s (div_pos ha hd)
  filter_upwards [hnear] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have hb : |t-s| * β ≤ a/2 := by
    have hs := (lt_div_iff₀ hd).mp ht
    nlinarith only [hs, abs_nonneg (t-s)]
  intro x v
  let n := ∑ i, v i ^ 2
  have hn : 0 ≤ n := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h₀ : a * n ≤ realQuadraticAt (affineField A B s) x v := hell x v
  have hr : -( |t-s| * (β*n)) ≤ (t-s) * realQuadraticAt B x v := by
    have h := mul_le_mul_of_nonneg_left (hbound x v) (abs_nonneg (t-s))
    rw [← abs_mul] at h
    exact (neg_le_neg h).trans ((abs_le.mp le_rfl).1)
  have hz := mul_le_mul_of_nonneg_right hb hn
  change (a/2) * n ≤ realQuadraticAt (affineField A B t) x v
  rw [affine_realQuadraticAt] at h₀ ⊢
  nlinarith only [h₀, hr, hz]

/-- The exceptional material parameters have countable cardinality when
one endpoint has disjoint real Bloch spectra. The local resultant is
continued using the physical exponential energy estimate. -/
theorem affineCollisionParameters_countable_of_separated_endpoint (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (t₀ t₁ : ℝ) (k₀ k₁ : Phase)
    (hsym : ∀ s x i j, affineField A B s x i j = affineField A B s x j i)
    {a : ℝ} (ha : 0 < a) (hell : ∀ s ∈ Icc t₀ t₁, RealElliptic (affineField A B s) a)
    (hlocal : ∀ s ∈ Icc t₀ t₁, ∀ᶠ t in 𝓝 s, ∃ b > 0, RealElliptic (affineField A B t) b)
    (hsep : SeparatedFibres (affineField A B t₁) k₀ k₁) :
    {s ∈ Icc t₀ t₁ | ¬ SeparatedFibres (affineField A B s) k₀ k₁}.Countable := by
  let a₀ := 4 * tensorNormSum B hB / a
  let S := affineCommonEnergies A B (Icc t₀ t₁) k₀ k₁
  have hs : IsClosed S := affineCommonEnergies_isClosed A B hA hB isClosed_Icc (fun s hs => ⟨a, ha, hell s hs⟩) k₀ k₁
  apply affineCollisionParameters_countable_of_forward A B hA hB t₀ t₁ a₀
    (fun s hs => ⟨a, ha, hell s hs⟩) k₀ k₁ hsep
  apply forwardCollisionBound_of_eventually_collisions
  intro t e ht ht₀ ht₁
  have hp := collisionCondensation_subset hs ht
  have hE := affineCommonEnergies_nonneg A B hA hB (fun s hs => ⟨a, ha, hell s hs⟩) k₀ k₁ (t,e) hp
  have hSpeed := affine_local_eigenEnergy_exponential A B hA hB k₀ t e hE ha (hell t hp.1) (hsym t)
  have hRaw := affine_two_phase_collision_persists_joint A B hA hB k₀ k₁ ht
    (fun p hp => hp.2) hE (hlocal t hp.1) (Eventually.of_forall hsym) hSpeed
  have hout : ∀ᶠ s in 𝓝[>] t, s < t₁ := nhdsWithin_le_nhds (gt_mem_nhds ht₁)
  filter_upwards [nhdsWithin_le_nhds hRaw, hout, self_mem_nhdsWithin] with s hsraw hs₁ hts
  obtain ⟨f, hsSpeed, h₀, h₁⟩ := hsraw
  have hsI : s ∈ Icc t₀ t₁ := ⟨ht₀.trans hts.le, hs₁.le⟩
  have hbound := hsSpeed (hell s hsI) h₀
  rw [abs_of_nonneg (sub_nonneg.mpr hts.le)] at hbound
  exact ⟨f, ⟨hsI,h₀,h₁⟩, hbound⟩

/-- The countability theorem with a pointwise form bound on the direction
of the affine line, which supplies admissible neighbourhoods at the endpoints. -/
theorem affineCollisionParameters_countable_of_pointwise_quadratic (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (t₀ t₁ : ℝ) (k₀ k₁ : Phase)
    (hsym : ∀ s x i j, affineField A B s x i j = affineField A B s x j i)
    {a β : ℝ} (ha : 0 < a) (hell : ∀ s ∈ Icc t₀ t₁, RealElliptic (affineField A B s) a)
    (hβ : 0 ≤ β) (hbound : ∀ x (v : Phase), |∑ i, ∑ j, B x i j * (v i * v j)| ≤ β * (∑ i, v i ^ 2))
    (hsep : SeparatedFibres (affineField A B t₁) k₀ k₁) :
    {s ∈ Icc t₀ t₁ | ¬ SeparatedFibres (affineField A B s) k₀ k₁}.Countable := by
  apply affineCollisionParameters_countable_of_separated_endpoint A B hA hB t₀ t₁ k₀ k₁ hsym ha hell _ hsep
  intro s hs
  filter_upwards [eventually_affine_elliptic_of_pointwise_quadratic A B s a β ha hβ (hell s hs) hbound] with t ht
  exact ⟨a / 2, by positivity, ht⟩

/-- Reverse the affine segment to use the constant-tensor spectral
separation at material parameter zero. -/
theorem affineCollisionParameters_countable_of_separated_start (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (k₀ k₁ : Phase)
    (hsym : ∀ s x i j, affineField A B s x i j = affineField A B s x j i)
    {a β : ℝ} (ha : 0 < a) (hell : ∀ s ∈ Icc (0 : ℝ) 1, RealElliptic (affineField A B s) a)
    (hβ : 0 ≤ β) (hbound : ∀ x (v : Phase), |∑ i, ∑ j, B x i j * (v i * v j)| ≤ β * (∑ i, v i ^ 2))
    (hsep : SeparatedFibres A k₀ k₁) :
    {s ∈ Icc (0 : ℝ) 1 | ¬ SeparatedFibres (affineField A B s) k₀ k₁}.Countable := by
  let A₁ := affineField A B 1
  let D : Field := fun x i j => -B x i j
  have hD : BoundedField D := by
    obtain ⟨b, hb⟩ := hB.bound
    exact ⟨fun i j => (hB.measurable i j).neg, ⟨b, fun i j => by simpa only [D, abs_neg] using hb i j⟩⟩
  have hrev (t : ℝ) : affineField A₁ D t = affineField A B (1-t) := by
    funext x i j
    simp only [A₁, D, affineField]
    ring
  have hell₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : RealElliptic (affineField A₁ D t) a := by
    rw [hrev]
    exact hell _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hs₁ : SeparatedFibres (affineField A₁ D 1) k₀ k₁ := by
    rw [hrev, sub_self, show affineField A B 0 = A from by funext x i j; simp [affineField]]
    exact hsep
  have hβ₁ (x : Cell) (v : Phase) : |∑ i, ∑ j, D x i j * (v i * v j)| ≤ β * (∑ i, v i ^ 2) := by
    simpa only [D, neg_mul, Finset.sum_neg_distrib, abs_neg] using hbound x v
  have h := affineCollisionParameters_countable_of_pointwise_quadratic A₁ D
    (affineField_bounded A B hA hB 1) hD 0 1 k₀ k₁ (fun t => by rw [hrev]; exact hsym _)
    ha hell₁ hβ hβ₁ hs₁
  apply (h.image (fun t => 1-t)).mono
  rintro s ⟨hs, hbad⟩
  have ht : 1-s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have he : 1 - (1 - s) = s := by ring
  exact ⟨1-s, ⟨ht, by rw [hrev, he]; exact hbad⟩, he⟩

end PeriodicAcoustic
