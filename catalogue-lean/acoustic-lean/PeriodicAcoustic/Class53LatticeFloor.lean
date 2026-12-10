import PeriodicAcoustic.Class53CoerciveComparisons
import PeriodicAcoustic.LowModeMass

/-! The general constant comparison grows quadratically in the Fourier
labels, so the exact seed for a bounded energy window is finite. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class53

/-- A phase-uniform exterior floor in the units of the physical
constant kinetic diagonal. -/
theorem constantMatrixDiagonal_outside_modeCube_floor (C : MaterialMatrix) (a B : ℝ)
    (ha : 0 ≤ a) (hC : ConstantMatrixLower C a) (k : Phase) (hB : ∀ j, |k j| ≤ B)
    (K : ℕ) (hδ : 0 ≤ 2*Real.pi*((K : ℝ)+1)-B) (r : Index) (hr : r ∉ modeCube K) :
    a*(2*Real.pi*((K : ℝ)+1)-B)^2 ≤ constantMatrixDiagonal C k r := by
  obtain ⟨j,hj⟩ : ∃ j, r j ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    simpa only [modeCube,Fintype.mem_piFinset,not_forall] using hr
  have hsize : (K : ℤ)+1 ≤ |r j| := by
    simp only [Finset.mem_Icc] at hj
    rcases le_or_gt 0 (r j) with hp|hp
    · rw [abs_of_nonneg hp]
      omega
    · rw [abs_of_neg hp]
      omega
  have hsizeR : (K : ℝ)+1 ≤ |(r j : ℝ)| := by exact_mod_cast hsize
  have htri := abs_sub (momentum k r j) (k j)
  have hsub : momentum k r j-k j = 2*Real.pi*(r j : ℝ) := by simp [momentum]
  rw [hsub,abs_mul,abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)] at htri
  have hm : 2*Real.pi*((K : ℝ)+1)-B ≤ |momentum k r j| := by
    linarith only [htri,hB j,mul_le_mul_of_nonneg_left hsizeR (show 0 ≤ 2*Real.pi by positivity)]
  have hmomentum : (2*Real.pi*((K : ℝ)+1)-B)^2 ≤ modeWeight k r := by
    calc
      _ ≤ |momentum k r j|^2 := (sq_le_sq₀ hδ (abs_nonneg _)).mpr hm
      _ = momentum k r j^2 := sq_abs _
      _ ≤ modeWeight k r :=
        Finset.single_le_sum (fun i _ => sq_nonneg (momentum k r i)) (Finset.mem_univ j)
  exact (mul_le_mul_of_nonneg_left hmomentum ha).trans (constantMatrixDiagonal_lower C a hC k r)

/-- One cube works for every comparison with the same strictly positive
constant and every phase in the same coordinate bound. -/
theorem exists_uniform_modeCube_constantMatrixDiagonal_above (a B upper : ℝ) (ha : 0 < a) :
    ∃ K : ℕ, ∀ (C : MaterialMatrix), ConstantMatrixLower C a →
      ∀ k : Phase, (∀ j, |k j| ≤ B) →
      ∀ r ∉ modeCube K, upper < constantMatrixDiagonal C k r := by
  let M : ℝ := max 1 (upper/a)
  have hπ : 0 < 2*Real.pi := by positivity
  obtain ⟨K,hK⟩ := exists_nat_gt ((B+M)/(2*Real.pi))
  have hKm := (div_lt_iff₀ hπ).mp hK
  let δ : ℝ := 2*Real.pi*((K : ℝ)+1)-B
  have hMδ : M < δ := by
    dsimp only [δ]
    nlinarith only [hKm,Real.pi_pos]
  have hδ₁ : 1 < δ := (le_max_left _ _).trans_lt hMδ
  have hδ₀ : 0 ≤ δ := (by norm_num : (0 : ℝ) ≤ 1).trans hδ₁.le
  have hUpper : upper < a*δ := by
    have h := (div_lt_iff₀ ha).mp ((le_max_right 1 (upper/a)).trans_lt hMδ)
    rwa [mul_comm] at h
  have hδ₂ : δ ≤ δ^2 := by
    nlinarith only [mul_nonneg hδ₀ (sub_nonneg.mpr hδ₁.le)]
  refine ⟨K,fun C hC k hB r hr => ?_⟩
  exact (hUpper.trans_le (mul_le_mul_of_nonneg_left hδ₂ ha.le)).trans_le
    (constantMatrixDiagonal_outside_modeCube_floor C a B ha.le hC k hB K hδ₀ r hr)

/-- The exact sublevel seed, filtered from a finite verified index cube. -/
def constantComparisonSeed (C : MaterialMatrix) (k : Phase) (upper : ℝ) (K : ℕ) : Finset Index := by
  classical
  exact (modeCube K).filter fun r => constantMatrixDiagonal C k r ≤ upper

theorem mem_constantComparisonSeed_iff (C : MaterialMatrix) (k : Phase) (upper : ℝ) (K : ℕ)
    (hK : ∀ r ∉ modeCube K, upper < constantMatrixDiagonal C k r) (r : Index) :
    r ∈ constantComparisonSeed C k upper K ↔ constantMatrixDiagonal C k r ≤ upper := by
  classical
  rw [constantComparisonSeed,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨Classical.byContradiction fun hr => (hK r hr).not_ge h,h⟩⟩

/-- Every strict constant comparison admits an exact finite seed at any
real phase and finite energy ceiling. -/
theorem exists_exact_constantComparisonSeed (C : MaterialMatrix) (a : ℝ)
    (hC : ConstantMatrixLower C a) (ha : 0 < a) (k : Phase) (upper : ℝ) :
    ∃ K : ℕ, ∀ r : Index,
      r ∈ constantComparisonSeed C k upper K ↔ constantMatrixDiagonal C k r ≤ upper := by
  let B := ∑ j, |k j|
  have hB : ∀ j, |k j| ≤ B :=
    fun j => Finset.single_le_sum (fun i _ => abs_nonneg (k i)) (Finset.mem_univ j)
  obtain ⟨K,hK⟩ := exists_uniform_modeCube_constantMatrixDiagonal_above a B upper ha
  exact ⟨K,mem_constantComparisonSeed_iff C k upper K (hK C hC k hB)⟩

/-- Any input set containing the certified seed has strict exterior
diagonal excess at every energy below its ceiling. -/
theorem constantMatrixDiagonal_above_of_seed_subset (C : MaterialMatrix) (k : Phase)
    (upper E : ℝ) (K : ℕ) (hK : ∀ r ∉ modeCube K, upper < constantMatrixDiagonal C k r)
    (F : Finset Index) (hF : constantComparisonSeed C k upper K ⊆ F) (hE : E ≤ upper)
    (r : Index) (hr : r ∉ F) : E < constantMatrixDiagonal C k r := by
  apply hE.trans_lt
  exact lt_of_not_ge (fun h => hr (hF ((mem_constantComparisonSeed_iff C k upper K hK r).mpr h)))

end PeriodicAcoustic.Class53
