import PeriodicAcoustic.Class62PreliminaryCertificate

/-! The actual axial and vertical labels, and their unique positions in
the principal detuning arrays. -/

namespace PeriodicAcoustic.Class62.DetuningGrid

theorem width_pos (g : DetuningGrid) : 0 < g.width := by
  unfold width
  omega

theorem contains_eq_true_iff (g : DetuningGrid) (p : DetuningRow) :
    g.contains p = true ↔ -5 ≤ p.1 ∧ p.1 ≤ 4 ∧ p.2.natAbs ≤ g.radius := by
  simp [contains]

theorem row_index (g : DetuningGrid) (p : DetuningRow) (hp : g.contains p = true) :
    g.row (g.index p) = p := by
  obtain ⟨ha, _, hr⟩ := (contains_eq_true_iff g p).mp hp
  let a := (p.1+5).toNat
  let r := (p.2+(g.radius : ℤ)).toNat
  have ha' : (a : ℤ) = p.1+5 := by dsimp [a]; omega
  have hr' : (r : ℤ) = p.2+g.radius := by dsimp [r]; omega
  have hrw : r < g.width := by unfold width; omega
  have hDiv : (a*g.width+r)/g.width = a := by
    rw [Nat.mul_comm, Nat.mul_add_div (width_pos g), Nat.div_eq_of_lt hrw, add_zero]
  have hMod : (a*g.width+r)%g.width = r := Nat.mul_add_mod_of_lt hrw
  change (((((a*g.width+r)/g.width : ℕ) : ℤ)-5),
    ((((a*g.width+r)%g.width : ℕ) : ℤ)-(g.radius : ℤ))) = p
  rw [hDiv, hMod, ha', hr']
  exact Prod.ext (by omega) (by omega)

theorem index_lt_size (g : DetuningGrid) (p : DetuningRow) (hp : g.contains p = true) :
    g.index p < g.size := by
  obtain ⟨ha, hb, hr⟩ := (contains_eq_true_iff g p).mp hp
  let a := (p.1+5).toNat
  let r := (p.2+(g.radius : ℤ)).toNat
  have ar : a+1 ≤ 10 := by dsimp [a]; omega
  have hr' : (r : ℤ) = p.2+g.radius := by dsimp [r]; omega
  have hrw : r < g.width := by unfold width; omega
  change a*g.width+r < 10*g.width
  calc
    _ < a*g.width+g.width := Nat.add_lt_add_left hrw _
    _ = (a+1)*g.width := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ ar

theorem index_inj_of_contains (g : DetuningGrid) {p q : DetuningRow}
    (hp : g.contains p = true) (hq : g.contains q = true) : g.index p = g.index q ↔ p = q := by
  constructor
  · intro he
    have h := congrArg g.row he
    rwa [row_index g p hp, row_index g q hq] at h
  · rintro rfl
    rfl

theorem index_row (g : DetuningGrid) (i : ℕ) : g.index (g.row i) = i := by
  let a := i/g.width
  let r := i%g.width
  have ha : ((a : ℤ)-5+5).toNat = a := by simp
  have hr : ((r : ℤ)-(g.radius : ℤ)+(g.radius : ℤ)).toNat = r := by simp
  change ((a : ℤ)-5+5).toNat*g.width+((r : ℤ)-(g.radius : ℤ)+(g.radius : ℤ)).toNat = i
  rw [ha, hr, Nat.mul_comm a, Nat.add_comm]
  exact Nat.mod_add_div _ _

theorem row_contains (g : DetuningGrid) (i : ℕ) (hi : i < g.size) :
    g.contains (g.row i) = true := by
  apply (contains_eq_true_iff g _).mpr
  have hDiv : i/g.width < 10 := (Nat.div_lt_iff_lt_mul (width_pos g)).mpr (by
    simpa [size, Nat.mul_comm] using hi)
  have hMod : i%g.width < g.width := Nat.mod_lt _ (width_pos g)
  unfold width at hMod
  let a := i/g.width
  let r := i%g.width
  have ha : (a : ℤ) ≤ 9 := by exact_mod_cast (Nat.le_of_lt_succ hDiv)
  have hr : (r : ℤ) ≤ 2*(g.radius : ℤ) := by exact_mod_cast (Nat.le_of_lt_succ hMod)
  have ha₀ : 0 ≤ (a : ℤ) := Int.natCast_nonneg _
  have hr₀ : 0 ≤ (r : ℤ) := Int.natCast_nonneg _
  change -5 ≤ (a : ℤ)-5 ∧ (a : ℤ)-5 ≤ 4 ∧ ((r : ℤ)-(g.radius : ℤ)).natAbs ≤ g.radius
  omega

end PeriodicAcoustic.Class62.DetuningGrid

