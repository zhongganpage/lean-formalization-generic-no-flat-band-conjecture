import PeriodicAcoustic.Class63WindowData

/-! Exact finite disks, next exterior energies, and physical free-block
margins for the seven Class 63 comparisons. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class63

abbrev TransverseIndex := Fin 2 → ℤ

def transverseEnergyQ (r : WindowRow) (m : TransverseIndex) : ℚ :=
  ((m 0 : ℚ)+r.β₁)^2+((m 1 : ℚ)+r.β₂)^2

noncomputable def transverseEnergy (r : WindowRow) (m : TransverseIndex) : ℝ :=
  ((m 0 : ℝ)+r.transversePhase 0)^2+((m 1 : ℝ)+r.transversePhase 1)^2

theorem transverseEnergyQ_cast (r : WindowRow) (m : TransverseIndex) :
    (transverseEnergyQ r m : ℝ) = transverseEnergy r m := by
  simp only [transverseEnergyQ,transverseEnergy,WindowRow.transversePhase,Matrix.cons_val_zero,
    Matrix.cons_val_one,Rat.cast_add,Rat.cast_pow,Rat.cast_intCast]

/-- Executable centered lattice box containing all labels below the
largest exterior threshold in this table. -/
def transverseSeedBox : Finset TransverseIndex :=
  ((Finset.range 13).product (Finset.range 13)).image
    (fun p => ![(p.1 : ℤ)-6,(p.2 : ℤ)-6])

def transverseDisk (r : WindowRow) : Finset TransverseIndex :=
  transverseSeedBox.filter fun m => transverseEnergyQ r m ≤ r.core

private theorem transverse_coordinate_small (b : ℚ) (hb : 0 ≤ b) (hb' : b ≤ 1/2) (m : ℤ)
    (hm : ((m : ℚ)+b)^2 ≤ 137/4) : -6 ≤ m ∧ m ≤ 6 := by
  have hAbs : |(m : ℚ)+b| < 13/2 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℚ) ≤ 13/2)).mp
    rw [sq_abs]
    linarith only [hm]
  have hm₀ : (-7 : ℚ) < (m : ℚ) := by linarith only [(abs_lt.mp hAbs).1,hb']
  have hm₁ : (m : ℚ) < 7 := by linarith only [(abs_lt.mp hAbs).2,hb]
  have hmi₀ : (-7 : ℤ) < m := by exact_mod_cast hm₀
  have hmi₁ : m < (7 : ℤ) := by exact_mod_cast hm₁
  omega

theorem transverseSeedBox_complete (i : Fin 7) (m : TransverseIndex)
    (hm : transverseEnergyQ (windowRow i) m ≤ 137/4) : m ∈ transverseSeedBox := by
  let r := windowRow i
  obtain ⟨hβ₁,hβ₁',hβ₂,hβ₂',_⟩ := windowRow_phase_bounds i
  have hm₀ : ((m 0 : ℚ)+r.β₁)^2 ≤ 137/4 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans hm
  have hm₁ : ((m 1 : ℚ)+r.β₂)^2 ≤ 137/4 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans hm
  obtain ⟨hl₀,hu₀⟩ := transverse_coordinate_small r.β₁ hβ₁ hβ₁' _ hm₀
  obtain ⟨hl₁,hu₁⟩ := transverse_coordinate_small r.β₂ hβ₂ hβ₂' _ hm₁
  let a := (m 0+6).toNat
  let b := (m 1+6).toNat
  have ha : (a : ℤ) = m 0+6 := Int.toNat_of_nonneg (by omega)
  have hb : (b : ℤ) = m 1+6 := Int.toNat_of_nonneg (by omega)
  apply Finset.mem_image.mpr
  refine ⟨(a,b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr (by omega)⟩, ?_⟩
  change ![(a : ℤ)-6,(b : ℤ)-6] = m
  rw [ha,hb,add_sub_cancel_right,add_sub_cancel_right]
  funext j
  fin_cases j <;> rfl

/-- The executable disk has precisely the indicated infinite-lattice
membership condition. -/
theorem mem_transverseDisk_iff (i : Fin 7) (m : TransverseIndex) :
    m ∈ transverseDisk (windowRow i) ↔ transverseEnergyQ (windowRow i) m ≤ (windowRow i).core := by
  rw [transverseDisk,Finset.mem_filter]
  refine ⟨And.right,fun hm => ⟨?_,hm⟩⟩
  exact transverseSeedBox_complete i m (hm.trans ((windowRow_numeric i).2.2.1.le.trans
    (windowRow_phase_bounds i).2.2.2.2))

set_option maxHeartbeats 2000000 in
private theorem seedBox_exterior_certificate : ∀ (i : Fin 7) (m : transverseSeedBox),
    transverseEnergyQ (windowRow i) m ≤ (windowRow i).core ∨
      (windowRow i).next ≤ transverseEnergyQ (windowRow i) m := by
  intro i
  fin_cases i <;> decide +kernel

/-- The stated exterior energy is a lower bound on every omitted
transverse label, including all labels outside the executable box. -/
theorem transverseDisk_exterior_energy (i : Fin 7) (m : TransverseIndex)
    (hm : m ∉ transverseDisk (windowRow i)) :
    (windowRow i).next ≤ transverseEnergyQ (windowRow i) m := by
  by_cases hb : m ∈ transverseSeedBox
  · exact (seedBox_exterior_certificate i ⟨m,hb⟩).resolve_left
      (fun h => hm ((mem_transverseDisk_iff i m).mpr h))
  · have hSize : (137/4 : ℚ) < transverseEnergyQ (windowRow i) m :=
      lt_of_not_ge (fun h => hb (transverseSeedBox_complete i m h))
    exact (windowRow_phase_bounds i).2.2.2.2.trans hSize.le

set_option maxHeartbeats 2000000 in
private theorem seedBox_next_attained : ∀ i : Fin 7, ∃ m : transverseSeedBox,
    transverseEnergyQ (windowRow i) m = (windowRow i).next := by
  intro i
  fin_cases i <;> decide +kernel

theorem transverseDisk_exterior_next_attained (i : Fin 7) :
    ∃ m : TransverseIndex, m ∉ transverseDisk (windowRow i) ∧
      transverseEnergyQ (windowRow i) m = (windowRow i).next := by
  obtain ⟨m,hm⟩ := seedBox_next_attained i
  refine ⟨m,fun h => ?_,hm⟩
  have h' := (mem_transverseDisk_iff i m).mp h
  rw [hm] at h'
  exact (not_le_of_gt (windowRow_numeric i).2.2.1) h'

set_option maxHeartbeats 2000000 in
/-- The finite lift has two copies of each of the four axial rows. -/
theorem transverseDisk_liftSize (i : Fin 7) :
    8*(transverseDisk (windowRow i)).card = (windowRow i).liftSize := by
  fin_cases i <;> decide +kernel

/-- The full physical free detuning has the stated uniform positive
margin outside the literal disk for each energy in the panel. -/
theorem transverseDisk_exterior_detuning (i : Fin 7) (m : TransverseIndex)
    (hm : m ∉ transverseDisk (windowRow i)) {e : ℝ}
    (he : e ≤ ((windowRow i).upper : ℝ)) :
    ((windowRow i).next : ℝ)-((windowRow i).upper : ℝ) ≤
      |transverseEnergy (windowRow i) m-e| := by
  have hNext : ((windowRow i).next : ℝ) ≤ transverseEnergy (windowRow i) m := by
    rw [← transverseEnergyQ_cast]
    exact_mod_cast transverseDisk_exterior_energy i m hm
  have h₀ : ((windowRow i).upper : ℝ)+15 < ((windowRow i).next : ℝ) := by
    exact_mod_cast (windowRow_numeric i).2.1
  have h : 0 ≤ transverseEnergy (windowRow i) m-e := by linarith only [he,h₀,hNext]
  rw [abs_of_nonneg h]
  exact sub_le_sub hNext he

end PeriodicAcoustic.Class63
