import PeriodicAcoustic.RationalComplexFourier
import PeriodicAcoustic.RationalResidual

/-! Finite verification of the sharp Fourier floor on the entire exterior. -/

open scoped BigOperators

namespace PeriodicAcoustic

/-- Inside the cube check every relevant label directly. Outside the cube,
one shifted component alone suffices for positivity. -/
def rationalExteriorFloorPasses (a upper h : ℚ) (k b : Fin 3 → ℚ)
    (S : Finset Index) (N : ℕ) (K : ℚ) : Bool :=
  decide (0 < a ∧ K ≤ (N : ℚ) + 1 ∧ (∀ j, |k j| ≤ K) ∧
    upper * (∑ j, (b j)^2) + h < a * ((N : ℚ) + 1 - K)^2 ∧
    ∀ n : (RationalTensor.cube N \ S : Finset Index), 0 < rationalSharpExteriorWeight a upper h k b n.1)

private theorem rational_momentum_floor (k : Fin 3 → ℚ) (N : ℕ) (K : ℚ)
    (hK : K ≤ (N : ℚ) + 1) (hk : ∀ j, |k j| ≤ K) {n : Index} (hn : n ∉ modeCube N) :
    ((N : ℚ) + 1 - K)^2 ≤ ∑ j, ((n j : ℚ) + k j)^2 := by
  obtain ⟨j, hj⟩ : ∃ j, n j ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    simpa only [modeCube, Fintype.mem_piFinset, not_forall] using hn
  have hsize : (N : ℤ) + 1 ≤ |n j| := by
    simp only [Finset.mem_Icc] at hj
    rcases le_or_gt 0 (n j) with hp | hp
    · rw [abs_of_nonneg hp]
      omega
    · rw [abs_of_neg hp]
      omega
  have hr : (N : ℚ) + 1 ≤ |(n j : ℚ)| := by exact_mod_cast hsize
  have htri := abs_sub ((n j : ℚ) + k j) (k j)
  rw [add_sub_cancel_right] at htri
  have hmoment : (N : ℚ) + 1 - K ≤ |(n j : ℚ) + k j| := by linarith only [hr, htri, hk j]
  calc
    _ ≤ ((n j : ℚ) + k j)^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (sub_nonneg.mpr hK) (abs_nonneg _)).mpr hmoment
    _ ≤ _ := Finset.single_le_sum (f := fun i : Fin 3 => ((n i : ℚ) + k i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)

/-- A passing finite comparison gives a strictly positive weight for every
exterior Fourier mode, including indices outside the checked cube. -/
theorem rationalExteriorFloorPasses_sound (a upper h : ℚ) (k b : Fin 3 → ℚ)
    (S : Finset Index) (N : ℕ) (K : ℚ) (hpass : rationalExteriorFloorPasses a upper h k b S N K = true) :
    0 < a ∧ ∀ n ∉ S, 0 < rationalSharpExteriorWeight a upper h k b n := by
  obtain ⟨ha, hK, hk, htail, hfinite⟩ := of_decide_eq_true hpass
  refine ⟨ha, fun n hn => ?_⟩
  by_cases hN : n ∈ modeCube N
  · exact hfinite ⟨n, Finset.mem_sdiff.mpr ⟨(RationalTensor.cube_eq_modeCube N).symm ▸ hN, hn⟩⟩
  · have hg := mul_le_mul_of_nonneg_left (rational_momentum_floor k N K hK hk hN) ha.le
    unfold rationalSharpExteriorWeight
    linarith only [htail, hg]

/-- Every strictly positive exterior floor can be certified with a wide
enough finite cube and a rational bound on the real phase coordinates. -/
theorem exists_rationalExteriorFloorPasses (a upper h : ℚ) (k b : Fin 3 → ℚ)
    (S : Finset Index) (ha : 0 < a) (hw : ∀ n ∉ S, 0 < rationalSharpExteriorWeight a upper h k b n) :
    ∃ (N : ℕ) (K : ℚ), rationalExteriorFloorPasses a upper h k b S N K = true := by
  let K := ∑ j, |k j|
  let B := upper * (∑ j, (b j)^2) + h
  let R := max 1 (B/a + 1)
  obtain ⟨N, hN⟩ := exists_nat_ge (K + R)
  have hR₁ : 1 ≤ R := le_max_left _ _
  have hR₂ : B/a + 1 ≤ R := le_max_right _ _
  have hT : R ≤ (N : ℚ) + 1 - K := by linarith
  have hK : K ≤ (N : ℚ) + 1 := by linarith
  have hB : B < a*R := by
    have hBR : B/a < R := by linarith
    simpa only [mul_comm a R] using (div_lt_iff₀ ha).mp hBR
  have hRpow : R ≤ R^2 := by nlinarith only [hR₁, mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hR₁)]
  have hTpow := (sq_le_sq₀ (show 0 ≤ R by linarith) (sub_nonneg.mpr hK)).mpr hT
  refine ⟨N,K,decide_eq_true ?_⟩
  refine ⟨ha,hK,?_,?_,fun n => hw n.1 (Finset.mem_sdiff.mp n.2).2⟩
  · intro j
    exact Finset.single_le_sum (f := fun i : Fin 3 => |k i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  · exact hB.trans_le (mul_le_mul_of_nonneg_left (hRpow.trans hTpow) ha.le)

end PeriodicAcoustic
