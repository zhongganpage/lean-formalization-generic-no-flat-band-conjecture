import PeriodicAcoustic.RealFlatness
import PeriodicAcoustic.FreeFibre

/-! The tensor-dependent periodic Rayleigh threshold for the low-energy window. -/

noncomputable section

open Set MeasureTheory UnitAddTorus Filter
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Periodic Rayleigh quotients on nonzero mean-zero form-domain vectors. -/
def periodicRayleighSet (A : Field) : Set ℝ :=
  {q | ∃ u : FormVector 0, u.val ≠ 0 ∧ mFourierCoeff u.val 0 = 0 ∧
    (weakForm A u u).re / ‖u.val‖^2 = q}

/-- Best lower bound of the periodic mean-zero Rayleigh quotient. -/
def periodicRayleighThreshold (A : Field) : ℝ := sInf (periodicRayleighSet A)

theorem periodicRayleighSet_nonempty (A : Field) : (periodicRayleighSet A).Nonempty := by
  let n : Index := fun _ => 1
  have hn : (0 : Index) ≠ n := by
    intro he
    have h := congrFun he (0 : Fin 3)
    norm_num [n] at h
  refine ⟨_, modeVector 0 n, (mFourierBasis (d := Fin 3)).orthonormal.ne_zero n, ?_, rfl⟩
  change mFourierCoeff (mFourierBasis (d := Fin 3) n) 0 = 0
  rw [← mFourierBasis_repr, HilbertBasis.repr_self]
  simp [lp.single_apply, Pi.single_eq_of_ne hn]

theorem periodicRayleigh_lowerBound {A : Field} {a : ℝ} (ha : 0 ≤ a) (hb : BoundedField A)
    (he : RealElliptic A a) : 4 * Real.pi^2 * a ∈ lowerBounds (periodicRayleighSet A) := by
  rintro q ⟨u, hu, hm, rfl⟩
  apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))).mpr
  have hg := periodic_gap _ hm (hasSum_sq_mFourierCoeff u.val).summable
    (gradient_parseval 0 u.val u.grad u.grad_coeff).summable
  rw [mass_eq_norm] at hg
  calc _ = a * (4 * Real.pi^2 * ‖u.val‖^2) := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left hg ha).trans (weakForm_floor hb he u)

theorem periodicRayleighThreshold_floor {A : Field} {a : ℝ} (ha : 0 ≤ a)
    (hb : BoundedField A) (he : RealElliptic A a) :
    4 * Real.pi^2 * a ≤ periodicRayleighThreshold A :=
  le_csInf (periodicRayleighSet_nonempty A) (periodicRayleigh_lowerBound ha hb he)

/-- The threshold is optimal among constants that bound every mean-zero
periodic Rayleigh quotient from below. -/
theorem periodicRayleighThreshold_isGLB {A : Field} {a : ℝ} (ha : 0 ≤ a)
    (hb : BoundedField A) (he : RealElliptic A a) :
    IsGLB (periodicRayleighSet A) (periodicRayleighThreshold A) :=
  isGLB_csInf (periodicRayleighSet_nonempty A) ⟨_, periodicRayleigh_lowerBound ha hb he⟩

theorem weakForm_constant_mode_left (A : Field) (u : FormVector 0) :
    weakForm A (modeVector 0 0) u = 0 := by
  have hz : ∀ᵐ x ∂(volume : Measure Cell), (0 : CellL2) x = 0 := Lp.coeFn_zero ..
  have hg (i : Fin 3) : (modeVector 0 0).grad i = 0 := by simp [modeVector, momentum]
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with x hx
  change pairing A x (fun i => (modeVector 0 0).grad i x) _ = 0
  simp only [hg, hx, pairing, inner_zero_left, mul_zero, Finset.sum_const_zero]

theorem periodic_present_mem_rayleighSet {A : Field} {E : ℝ} (hE : E ≠ 0)
    (hp : Present A 0 E) : E ∈ periodicRayleighSet A := by
  obtain ⟨u, hu, hw⟩ := hp
  refine ⟨u, hu, ?_, ?_⟩
  · have hc := hw (modeVector 0 0)
    rw [weakForm_constant_mode_left] at hc
    change 0 = (E : ℂ) * inner ℂ (mFourierBasis (d := Fin 3) 0) u.val at hc
    rw [← HilbertBasis.repr_apply_apply, mFourierBasis_repr] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (by exact_mod_cast hE)
  · rw [hw u, inner_self_eq_norm_sq_to_K]
    have h := sq_pos_of_pos (norm_pos_iff.mpr hu)
    simp [← Complex.ofReal_pow, ← Complex.ofReal_mul, h.ne']

/-- Every real energy strictly below the tensor-dependent periodic threshold
admits an omitting real phase. This includes zero via a twisted fibre. -/
theorem periodicRayleigh_noFlatOn (A : Field) (a : ℝ) (ha : 0 < a)
    (hb : BoundedField A) (he : RealElliptic A a) :
    NoFlatOn A (Iio (periodicRayleighThreshold A)) := by
  intro E hE
  by_cases hz : E = 0
  · subst E
    exact low_energy_noFlatOn A a ha hb he 0 ⟨le_rfl, by positivity⟩
  · refine ⟨0, fun hp => (not_le_of_gt hE) (csInf_le ?_ (periodic_present_mem_rayleighSet hz hp))⟩
    exact ⟨_, periodicRayleigh_lowerBound ha.le hb he⟩

theorem periodicRayleigh_omitted_in_open (A : Field) (a : ℝ) (ha : 0 < a)
    (hb : BoundedField A) (he : RealElliptic A a) (E : ℝ) (hE : E < periodicRayleighThreshold A)
    (U : Set Phase) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present A k E :=
  dense_iff_inter_open.mp (dense_phases_omitting A hb a ha he E
    (periodicRayleigh_noFlatOn A a ha hb he E hE)) U hU hne

/-- Explicit nonzero mean-zero competitors approach the best constant from above. -/
theorem periodicRayleigh_minimizingSequence {A : Field} {a : ℝ} (ha : 0 ≤ a)
    (hb : BoundedField A) (he : RealElliptic A a) :
    ∃ u : ℕ → FormVector 0, (∀ m, (u m).val ≠ 0 ∧ mFourierCoeff (u m).val 0 = 0) ∧
      Antitone (fun m => (weakForm A (u m) (u m)).re / ‖(u m).val‖^2) ∧
      Tendsto (fun m => (weakForm A (u m) (u m)).re / ‖(u m).val‖^2) atTop
        (𝓝 (periodicRayleighThreshold A)) := by
  obtain ⟨q, hq, ht, hm⟩ := exists_seq_tendsto_sInf (periodicRayleighSet_nonempty A)
    ⟨_, periodicRayleigh_lowerBound ha hb he⟩
  choose u hu hg hr using hm
  refine ⟨u, fun m => ⟨hu m, hg m⟩, ?_, ?_⟩
  · simpa only [hr] using hq
  · simpa only [hr, periodicRayleighThreshold] using ht

/-- The universal numeric lower bound is sharp as a bound on the periodic
Rayleigh threshold, with an actual periodic eigenfunction for the identity. -/
theorem identity_periodicRayleighThreshold :
    periodicRayleighThreshold identityField = 4 * Real.pi^2 := by
  have hb : BoundedField identityField := {
    measurable := fun _ _ => aestronglyMeasurable_const
    bound := ⟨1, fun i j => Eventually.of_forall fun _ => by
      by_cases h : i = j <;> simp [identityField, h]⟩ }
  have he : RealElliptic identityField 1 := by intro x v; simp [identityField, ite_mul, sq]
  apply le_antisymm
  · apply csInf_le ⟨_, periodicRayleigh_lowerBound zero_le_one hb he⟩
    exact periodic_present_mem_rayleighSet (by positivity) physical_first_shell_present
  · simpa only [mul_one] using periodicRayleighThreshold_floor zero_le_one hb he

end PeriodicAcoustic
