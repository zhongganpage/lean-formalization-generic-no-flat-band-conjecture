import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic

/-! The finite cyclic moment cutoff for the compressed pencil. -/

noncomputable section

open scoped InnerProductSpace BigOperators

namespace PeriodicAcoustic.Remark149

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def cyclicOrbit (S : Module.End ℂ V) (ξ : V) (j : ℕ) : V := (S ^ j) ξ

theorem cyclicOrbit_succ (S : Module.End ℂ V) (ξ : V) (j : ℕ) :
    cyclicOrbit S ξ (j+1) = S (cyclicOrbit S ξ j) := by
  rw [cyclicOrbit, pow_succ']
  rfl

def cyclicMoment (J S : Module.End ℂ V) (ξ : V) (j : ℕ) : ℂ :=
  inner ℂ ξ (J (cyclicOrbit S ξ j))

theorem cyclicGram_eq_moment (J S : Module.End ℂ V) (ξ : V)
    (hJS : ∀ v w, inner ℂ (S v) (J w) = inner ℂ v (J (S w))) (i j : ℕ) :
    inner ℂ (cyclicOrbit S ξ i) (J (cyclicOrbit S ξ j)) = cyclicMoment J S ξ (i+j) := by
  induction i generalizing j with
  | zero => simp [cyclicOrbit, cyclicMoment]
  | succ i ih =>
    rw [cyclicOrbit_succ, hJS, ← cyclicOrbit_succ, ih]
    congr 1
    omega

/-- If m is the first nonzero moment, every prefix of the orbit of length
at most m+1 is linearly independent. Pairing with a suitable later orbit
element isolates the largest nonzero coefficient of a dependence. -/
theorem linearIndependent_orbit_of_first_nonzero_moment (J S : Module.End ℂ V) (ξ : V)
    (hJS : ∀ v w, inner ℂ (S v) (J w) = inner ℂ v (J (S w)))
    {m k : ℕ} (hk : k ≤ m) (hm : cyclicMoment J S ξ m ≠ 0)
    (hzero : ∀ j < m, cyclicMoment J S ξ j = 0) :
    LinearIndependent ℂ (fun j : Fin (k+1) => cyclicOrbit S ξ j) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hci
  let F := Finset.univ.filter (fun j : Fin (k+1) => c j ≠ 0)
  have hi : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
  let j₀ := F.max' ⟨i, hi⟩
  have hj₀ : j₀ ∈ F := F.max'_mem _
  have hjc : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
  have hjm : (j₀ : ℕ) ≤ m := (Nat.le_of_lt_succ j₀.isLt).trans hk
  have h := congrArg (fun v => inner ℂ (cyclicOrbit S ξ (m-j₀)) (J v)) hc
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, map_zero, inner_zero_right,
    cyclicGram_eq_moment J S ξ hJS] at h
  rw [Finset.sum_eq_single j₀] at h
  · rw [Nat.sub_add_cancel hjm] at h
    exact (mul_ne_zero hjc hm) h
  · intro j _ hj
    by_cases hcz : c j = 0
    · simp [hcz]
    · have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcz⟩
      have hlt : j < j₀ := lt_of_le_of_ne (F.le_max' j hjF) hj
      rw [hzero _ (by omega), mul_zero]
  · simp

/-- The only input about the inertia is the maximal isotropic dimension.
Vanishing through 2κ forces all further moments to vanish. -/
theorem all_moments_zero_of_cutoff (J S : Module.End ℂ V) (ξ : V) (κ : ℕ)
    (hJS : ∀ v w, inner ℂ (S v) (J w) = inner ℂ v (J (S w)))
    (hIso : ∀ v : Fin (κ+1) → V, LinearIndependent ℂ v →
      (∀ i j, inner ℂ (v i) (J (v j)) = 0) → False)
    (hzero : ∀ j ≤ 2*κ, cyclicMoment J S ξ j = 0) :
    ∀ j, cyclicMoment J S ξ j = 0 := by
  classical
  by_contra! hn
  let m := Nat.find hn
  have hm : cyclicMoment J S ξ m ≠ 0 := Nat.find_spec hn
  have hmin : 2*κ < m := lt_of_not_ge (fun h => hm (hzero m h))
  have hw : ∀ j < m, cyclicMoment J S ξ j = 0 := fun j hj =>
    not_not.mp (Nat.find_min hn hj)
  have hind := linearIndependent_orbit_of_first_nonzero_moment J S ξ hJS
    (k := κ) (by omega : κ ≤ m) hm hw
  apply hIso _ hind
  intro i j
  rw [cyclicGram_eq_moment J S ξ hJS]
  exact hzero _ (by omega)

private theorem zero_of_sum_sq_norm {ι : Type*} [Fintype ι] (v : ι → ℂ)
    (h : (∑ i, ‖v i‖ ^ 2) = 0) : v = 0 := by
  classical
  funext i
  change v i = 0
  by_contra hn
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hle : ‖v i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
  rw [h] at hle
  exact hp.not_ge hle

/-- In nondegenerate signed coordinates, each coordinate projection is
injective on an isotropic span. The dimension is therefore at most each
inertia count, including the case where one count is zero. -/
theorem isotropic_card_le_min_of_signed_coordinates (J : Module.End ℂ V)
    {p q : ℕ} (P : V →ₗ[ℂ] (Fin p → ℂ)) (N : V →ₗ[ℂ] (Fin q → ℂ))
    (hcoord : ∀ x, (inner ℂ x (J x)).re = (∑ i, ‖P x i‖ ^ 2) - ∑ i, ‖N x i‖ ^ 2)
    (hjoint : ∀ x, P x = 0 → N x = 0 → x = 0)
    {ι : Type*} [Fintype ι] (v : ι → V) (hind : LinearIndependent ℂ v)
    (hgram : ∀ i j, inner ℂ (v i) (J (v j)) = 0) :
    Fintype.card ι ≤ min p q := by
  classical
  have hBound {n : ℕ} (T : V →ₗ[ℂ] (Fin n → ℂ))
      (hk : ∀ x, inner ℂ x (J x) = 0 → T x = 0 → x = 0) : Fintype.card ι ≤ n := by
    have hT : LinearIndependent ℂ (fun i => T (v i)) := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc i
      let z := ∑ j, c j • v j
      have hTz : T z = 0 := by simpa only [z, map_sum, map_smul] using hc
      have hz : inner ℂ z (J z) = 0 := by
        simp only [z, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
          inner_smul_right, hgram, mul_zero, Finset.sum_const_zero]
      exact Fintype.linearIndependent_iff.mp hind c (hk z hz hTz) i
    simpa using hT.fintype_card_le_finrank
  apply le_min
  · apply hBound P
    intro x hx hPx
    apply hjoint x hPx
    apply zero_of_sum_sq_norm
    have h := hcoord x
    simp [hx, hPx] at h
    exact h
  · apply hBound N
    intro x hx hNx
    apply hjoint x _ hNx
    apply zero_of_sum_sq_norm
    have h := hcoord x
    simp [hx, hNx] at h
    exact h.symm

theorem all_moments_zero_of_signed_coordinates (J S : Module.End ℂ V) (ξ : V)
    (hJS : ∀ v w, inner ℂ (S v) (J w) = inner ℂ v (J (S w))) {p q : ℕ}
    (P : V →ₗ[ℂ] (Fin p → ℂ)) (N : V →ₗ[ℂ] (Fin q → ℂ))
    (hcoord : ∀ x, (inner ℂ x (J x)).re = (∑ i, ‖P x i‖ ^ 2) - ∑ i, ‖N x i‖ ^ 2)
    (hjoint : ∀ x, P x = 0 → N x = 0 → x = 0)
    (hzero : ∀ j ≤ 2*min p q, cyclicMoment J S ξ j = 0) :
    ∀ j, cyclicMoment J S ξ j = 0 := by
  apply all_moments_zero_of_cutoff J S ξ (min p q) hJS _ hzero
  intro v hind hgram
  have h := isotropic_card_le_min_of_signed_coordinates J P N hcoord hjoint v hind hgram
  rw [Fintype.card_fin] at h
  omega

end PeriodicAcoustic.Remark149
