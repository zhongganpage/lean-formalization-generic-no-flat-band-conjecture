import PeriodicAcoustic.CutoffCommutator

/-! An analytic Fourier support for the pure finite-Fourier tensor can have
no exterior row with a unique active neighbor. -/

noncomputable section

open Set Filter UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace PeriodicAcoustic

private def diagonalQuadratic (B : Fin 3 → Fin 3 → ℂ) (v : Phase) : ℂ :=
  ∑ i, ∑ j, (v i : ℂ) * B i j * (v j : ℂ)

private theorem exists_diagonalQuadratic_ne_zero (B : Fin 3 → Fin 3 → ℂ)
    (hs : ∀ i j, B i j = B j i) (hB : ∃ i j, B i j ≠ 0) :
    ∃ v : Phase, diagonalQuadratic B v ≠ 0 := by
  by_contra! h
  have h0 := h ![1,0,0]
  have h1 := h ![0,1,0]
  have h2 := h ![0,0,1]
  have h01 := h ![1,1,0]
  have h02 := h ![1,0,1]
  have h12 := h ![0,1,1]
  simp [diagonalQuadratic, Fin.sum_univ_three] at h0 h1 h2 h01 h02 h12
  rw [h0, h1, ← hs 0 1] at h01
  rw [h0, h2, ← hs 0 2] at h02
  rw [h1, h2, ← hs 1 2] at h12
  have h₀₁ : B 0 1 = 0 := by linear_combination h01 / 2
  have h₀₂ : B 0 2 = 0 := by linear_combination h02 / 2
  have h₁₂ : B 1 2 = 0 := by linear_combination h12 / 2
  obtain ⟨i, j, hij⟩ := hB
  apply hij
  have h₁₀ := (hs 1 0).trans h₀₁
  have h₂₀ := (hs 2 0).trans h₀₂
  have h₂₁ := (hs 2 1).trans h₁₂
  fin_cases i <;> fin_cases j <;> assumption

private def momentumPolynomial (B : Fin 3 → Fin 3 → ℂ) (m n : Index) (k : Phase) : ℂ :=
  ∑ i, ∑ j, (momentum k m i : ℂ) * B i j * (momentum k n j : ℂ)

private theorem exists_nonzero_momentumPolynomial_in_open
    (B : Fin 3 → Fin 3 → ℂ) (hs : ∀ i j, B i j = B j i) (hB : ∃ i j, B i j ≠ 0)
    (m n : Index) (U : Set Phase) (hU : IsOpen U) (hU₀ : U.Nonempty) :
    ∃ k ∈ U, momentumPolynomial B m n k ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_diagonalQuadratic_ne_zero B hs hB
  obtain ⟨k₀, hk₀⟩ := hU₀
  let g (t : ℝ) (i : Fin 3) : ℝ := k₀ i + t * v i
  have hg : Continuous g := continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)
  have hzero : g 0 = k₀ := by ext i; simp [g]
  have hpre : g ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hg.continuousAt.preimage_mem_nhds (hU.mem_nhds (hzero.symm ▸ hk₀))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let t := δ / 2
  have ht : 0 < t := half_pos hδ
  have hplus : g t ∈ U := hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]; exact half_lt_self hδ)
  have hminus : g (-t) ∈ U := hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht]; exact half_lt_self hδ)
  by_contra! hz
  have hid : momentumPolynomial B m n (g t) + momentumPolynomial B m n (g (-t)) -
      2 * momentumPolynomial B m n (g 0) = 2 * (t : ℂ)^2 * diagonalQuadratic B v := by
    simp [momentumPolynomial, diagonalQuadratic, momentum, g, Fin.sum_univ_three]
    ring
  rw [hz _ hplus, hz _ hminus, hz _ (hzero.symm ▸ hk₀)] at hid
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  simp only [add_zero, mul_zero, sub_zero] at hid
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (pow_ne_zero 2 ht')) hv) hid.symm

private theorem coefficient_ne_zero_reverse (A : TrigTensor) {n m : Index}
    (h : ∃ i j, A.coefficient (n-m) i j ≠ 0) : ∃ i j, A.coefficient (m-n) i j ≠ 0 := by
  obtain ⟨i, j, hij⟩ := h
  refine ⟨i, j, ?_⟩
  rw [show m-n = -(n-m) by abel, A.coefficient_neg]
  exact (map_ne_zero (starRingEnd ℂ)).mpr hij

private theorem outgoing_of_coefficient_ne_zero (A : TrigTensor) {n m : Index}
    (h : ∃ i j, A.coefficient (m-n) i j ≠ 0) : m ∈ A.outgoing n := by
  classical
  by_contra hnot
  have hmn : m ≠ n := by rintro rfl; exact hnot (Finset.mem_insert_self _ _)
  have hp : m-n ∉ A.frequencies := by
    intro hmem
    apply hnot
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m-n, hmem, sub_add_cancel _ _⟩))
  have hn : -(m-n) ∉ A.frequencies := by
    intro hmem
    apply hnot
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-(m-n), hmem, by simp⟩))
  obtain ⟨i, j, hij⟩ := h
  exact hij (A.coefficient_eq_zero_of_outside (m-n) i j (sub_ne_zero.mpr hmn) hp hn)

/-- The active support of a continuous family of pure weak-fibre
eigenvectors on an open patch has no exterior row with one active
nonzero tensor coefficient. Analytic sections have the required continuity. -/
theorem no_unique_active_fourier_neighbor (A : TrigTensor) (E : ℝ) (U : Set Phase) (hU : IsOpen U)
    (u : (k : Phase) → FormVector k)
    (hcont : ∀ n : Index, ContinuousOn (fun k => mFourierCoeff (u k).val n) U)
    (heq : ∀ k ∈ U, ∀ w : FormVector k, weakForm A.field w (u k) = (E : ℂ) * inner ℂ w.val (u k).val)
    (n : Index) :
    let S := {m : Index | ∃ k ∈ U, mFourierCoeff (u k).val m ≠ 0}
    n ∉ S → ¬ ∃! m, m ∈ S ∧ ∃ i j, A.coefficient (n-m) i j ≠ 0 := by
  classical
  dsimp only
  let c (k : Phase) (m : Index) := mFourierCoeff (u k).val m
  let S := {m : Index | ∃ k ∈ U, c k m ≠ 0}
  intro hn
  rintro ⟨m, ⟨hm, hcoeff⟩, huniq⟩
  have hmout := outgoing_of_coefficient_ne_zero A (coefficient_ne_zero_reverse A hcoeff)
  have hrow (k : Phase) (hk : k ∈ U) : conj (A.blochEntry k m n) * c k m = 0 := by
    have h := heq k hk (modeVector k n)
    rw [weakForm_outgoing] at h
    change _ = (E : ℂ) * inner ℂ (mFourierBasis n) (u k).val at h
    rw [← HilbertBasis.repr_apply_apply, mFourierBasis_repr] at h
    have hn0 : c k n = 0 := by by_contra hne; exact hn ⟨k, hk, hne⟩
    change _ = (E : ℂ) * c k n at h
    rw [hn0, mul_zero, Finset.sum_eq_single m] at h
    · exact h
    · intro l _ hlm
      by_cases hl : c k l = 0
      · change _ * c k l = 0
        rw [hl, mul_zero]
      · have hlE : ∀ i j, A.coefficient (l-n) i j = 0 := by
          intro i j
          by_contra! hne
          exact hlm (huniq l ⟨⟨k, hk, hl⟩, coefficient_ne_zero_reverse A ⟨i,j,hne⟩⟩)
        simp [TrigTensor.blochEntry, hlE]
    · exact fun hnot => (hnot hmout).elim
  let V := U ∩ {k : Phase | c k m ≠ 0}
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro k ⟨hk, hne⟩
    have hc := (hcont m).continuousAt (hU.mem_nhds hk)
    exact inter_mem (hU.mem_nhds hk) (hc.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hne))
  obtain ⟨k₀, hk₀, hmil⟩ := hm
  have hV₀ : V.Nonempty := ⟨k₀, hk₀, hmil⟩
  obtain ⟨k, ⟨hk, hkm⟩, hp⟩ := exists_nonzero_momentumPolynomial_in_open
    (A.coefficient (m-n)) (A.coefficient_symmetric (m-n)) (coefficient_ne_zero_reverse A hcoeff) m n V hV hV₀
  exact (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hp) hkm) (hrow k hk)

end PeriodicAcoustic
