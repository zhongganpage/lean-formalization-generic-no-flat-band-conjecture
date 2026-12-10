import PeriodicAcoustic.Class62GlobalRowCertificate

/-! The finite interior obligation is exactly ten axial slices, each
using the 59 positions from vertical label −29 through 29. -/

namespace PeriodicAcoustic.Class62

theorem sharpenedInteriorRowsChecked_of_axial_slices
    (h : ∀ a : Fin 10, ∀ j : Fin 59,
      checkLocalSharpenedRow sharpenedStoredWitness (63*a.val+j.val+2) = true) :
    sharpenedInteriorRowsChecked := by
  intro i hi hr
  change i < 630 at hi
  change (((i%63 : ℕ) : ℤ)-31).natAbs ≤ 29 at hr
  have hRem : 2 ≤ i%63 ∧ i%63 ≤ 60 := by omega
  let a : Fin 10 := ⟨i/63, by omega⟩
  let j : Fin 59 := ⟨i%63-2, by omega⟩
  have hIndex : 63*a.val+j.val+2 = i := by
    dsimp [a,j]
    omega
  simpa only [hIndex] using h a j

theorem sharpenedInteriorRowsChecked_iff_axial_slices :
    sharpenedInteriorRowsChecked ↔
      ∀ a : Fin 10, ∀ j : Fin 59,
        checkLocalSharpenedRow sharpenedStoredWitness (63*a.val+j.val+2) = true := by
  refine ⟨?_,sharpenedInteriorRowsChecked_of_axial_slices⟩
  intro h a j
  have ha := a.isLt
  have hj := j.isLt
  apply h (63*a.val+j.val+2)
  · change 63*a.val+j.val+2 < 630
    omega
  · change ((((63*a.val+j.val+2)%63 : ℕ) : ℤ)-31).natAbs ≤ 29
    have hSmall : j.val+2 < 63 := by omega
    have hMod : (63*a.val+j.val+2)%63 = j.val+2 := by
      rw [Nat.mul_comm 63 a.val,add_assoc]
      exact Nat.mul_add_mod_of_lt hSmall
    rw [hMod]
    omega


theorem noFlatOn_sharpenedCutoff_of_axial_slices
    (h : ∀ a : Fin 10, ∀ j : Fin 59,
      checkLocalSharpenedRow sharpenedStoredWitness (63*a.val+j.val+2) = true) :
    NoFlatOn Class49.tensor.field (Set.Ici (372664*Real.pi^2)) :=
  noFlatOn_sharpenedCutoff_of_interior_certificate (sharpenedInteriorRowsChecked_of_axial_slices h)

end PeriodicAcoustic.Class62

