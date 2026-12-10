import PeriodicAcoustic.ConstantTensor
import PeriodicAcoustic.AxialLogCollisions

/-! The explicit dense family of two-phase collisions for positive constant
tensors. Each tensor separately has no flat energy. -/

noncomputable section

open Set
open scoped BigOperators

namespace PeriodicAcoustic

def denseCollisionDiagonal (b : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then (if i = 0 then b else 1) else 0

theorem denseCollisionDiagonal_symmetric (b : ℝ) (i j : Fin 3) :
    denseCollisionDiagonal b i j = denseCollisionDiagonal b j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [denseCollisionDiagonal, h, Ne.symm h]

def denseCollisionTensor (b : ℝ) : TrigTensor :=
  constantTensor (denseCollisionDiagonal b) (denseCollisionDiagonal_symmetric b)

def denseCollisionScale (N m : ℕ) : ℝ := 4 * (2 * (m : ℝ) + 1) / (4 * (N : ℝ)^2 - 1)

theorem denseCollisionTensor_noFlat (b : ℝ) (hb : 0 < b) :
    NoFlatOn (denseCollisionTensor b).field Set.univ := by
  let a := min b 1
  have ha : 0 < a := lt_min hb zero_lt_one
  apply constantTensor_noFlatOn_univ (denseCollisionDiagonal b) (denseCollisionDiagonal_symmetric b) a ha
  intro x v
  simp [denseCollisionDiagonal, Fin.sum_univ_three]
  have h0 := mul_le_mul_of_nonneg_right (min_le_left b 1) (sq_nonneg (v 0))
  have h1 := mul_le_mul_of_nonneg_right (min_le_right b 1) (sq_nonneg (v 1))
  have h2 := mul_le_mul_of_nonneg_right (min_le_right b 1) (sq_nonneg (v 2))
  nlinarith only [h0, h1, h2]

theorem denseCollisionTensor_present_both (N m : ℕ) (hN : 0 < N) :
    ∃ E, Present (denseCollisionTensor (denseCollisionScale N m)).field 0 E ∧
      Present (denseCollisionTensor (denseCollisionScale N m)).field (axialComparisonPhase 0) E := by
  let b := denseCollisionScale N m
  let n : Index := ![(N : ℤ), (m : ℤ), 0]
  let l : Index := ![0, (m : ℤ) + 1, 0]
  let E := constantModeEnergy (denseCollisionDiagonal b) 0 n
  refine ⟨E, (constantTensor_present_iff _ _ _ _).mpr ⟨n, rfl⟩,
    (constantTensor_present_iff _ _ _ _).mpr ⟨l, ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
  have hD : 0 < 4 * (N : ℝ)^2 - 1 := by nlinarith only [hn1, sq_nonneg ((N : ℝ) - 1)]
  simp [E, b, denseCollisionScale, constantModeEnergy, denseCollisionDiagonal, momentum,
    Fin.sum_univ_three, axialComparisonPhase, n, l]
  field_simp [hD.ne']
  ring

/-- A centered mesh with spacing `8/(4N²-1)` gives positive collision
scales arbitrarily close to every positive target, using arbitrarily large
values of `N`. -/
theorem exists_denseCollisionScale_near (x ε : ℝ) (hx : 0 < x) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ N > N₀, ∃ m : ℕ, 0 < denseCollisionScale N m ∧ |denseCollisionScale N m - x| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (N₀ : ℝ) (max 1 (4 / ε + 1)))
  have hN₀ : N₀ < N := by exact_mod_cast (le_max_left _ _).trans_lt hN
  have hN₁ : 1 < (N : ℝ) := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hN)
  have hNε : 4 / ε + 1 < (N : ℝ) := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hN)
  let D := 4 * (N : ℝ)^2 - 1
  have hD : 0 < D := by dsimp [D]; nlinarith only [hN₁, sq_nonneg ((N : ℝ) - 1)]
  have hDN : (N : ℝ) < D := by dsimp [D]; nlinarith only [hN₁, sq_nonneg ((N : ℝ) - 1)]
  have hDε : 4 / ε < D := by linarith only [hNε, hDN]
  have hgap : 4 / D < ε := by
    apply (div_lt_iff₀ hD).mpr
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hDε
  let y := x * D / 8
  let m := ⌊y⌋₊
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hm : (m : ℝ) ≤ y := Nat.floor_le hy
  have hmp : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
  have hpos : 0 < denseCollisionScale N m := by
    unfold denseCollisionScale
    apply div_pos _ hD
    positivity
  have he : denseCollisionScale N m - x = (8 * (m : ℝ) + 4 - 8 * y) / D := by
    unfold denseCollisionScale
    change _ / D - x = _
    dsimp [y]
    field_simp [hD.ne']
    ring
  have hlo : -4 ≤ 8 * (m : ℝ) + 4 - 8 * y := by linarith only [hmp]
  have hhi : 8 * (m : ℝ) + 4 - 8 * y ≤ 4 := by linarith only [hm]
  refine ⟨N, hN₀, m, hpos, abs_lt.mpr ⟨?_, ?_⟩⟩
  · rw [he]
    have hneg : -ε < (-4 : ℝ) / D := by rw [neg_div]; exact neg_lt_neg hgap
    exact hneg.trans_le (div_le_div_of_nonneg_right hlo hD.le)
  · rw [he]
    exact (div_le_div_of_nonneg_right hhi hD.le).trans_lt hgap

/-- In every neighborhood of an admissible scale, even an arbitrarily
large axial label gives a common energy in the prescribed phase panel. -/
theorem exists_denseCollisionParameter_noFlat_near (α s₀ ε : ℝ)
    (hs₀ : 0 < α + s₀) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ s, |s - s₀| < ε ∧ 0 < α + s ∧
      (∃ N > N₀, ∃ m, α + s = denseCollisionScale N m) ∧
      NoFlatOn (denseCollisionTensor (α+s)).field Set.univ ∧
      ∃ E, Present (denseCollisionTensor (α+s)).field 0 E ∧
        Present (denseCollisionTensor (α+s)).field (axialComparisonPhase 0) E := by
  obtain ⟨N, hN, m, hpos, hnear⟩ := exists_denseCollisionScale_near (α+s₀) ε hs₀ hε N₀
  let s := denseCollisionScale N m - α
  have hb : α + s = denseCollisionScale N m := by dsimp [s]; ring
  refine ⟨s, ?_, ?_, ⟨N, hN, m, hb⟩, ?_, ?_⟩
  · rw [show s-s₀ = denseCollisionScale N m-(α+s₀) by dsimp [s]; ring]
    exact hnear
  · rwa [hb]
  · rw [hb]
    exact denseCollisionTensor_noFlat _ hpos
  · rw [hb]
    exact denseCollisionTensor_present_both _ _ ((Nat.zero_le _).trans_lt hN)

end PeriodicAcoustic
