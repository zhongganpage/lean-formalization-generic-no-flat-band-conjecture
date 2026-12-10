import PeriodicAcoustic.Class59FreeBlockKinetic

/-! Exact divided coefficients between distinct high transverse components. -/

noncomputable section

namespace PeriodicAcoustic.Class59

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def crossComponent (β : TransversePhase) (e : ℝ) (m n : TransverseMode) : Prop :=
  highTransverse β e m ∧ highTransverse β e n ∧ ¬ highResonantComponent β e m n

theorem crossComponent_symm {β : TransversePhase} {e : ℝ} {m n : TransverseMode}
    (h : crossComponent β e m n) : crossComponent β e n m :=
  ⟨h.2.1,h.1,fun hPath => h.2.2 (highResonantComponent_symm hPath)⟩

theorem detuningThreshold_pos (i : Fin 5) : 0 < detuningThreshold i := by
  have h : ∀ j : Fin 5, 0 < detuningThreshold j := by decide +kernel
  exact h i

def componentDetuning (β : TransversePhase) (i : Fin 5) (m : TransverseMode) : ℝ :=
  freeTransverseEnergy β m - freeTransverseEnergy β (m - resonantShift i)

theorem abs_componentDetuning_ge (β : TransversePhase) (e : ℝ) (i : Fin 5)
    (m : TransverseMode) (h : crossComponent β e m (m - resonantShift i)) :
    (detuningThreshold i : ℝ) ≤ |componentDetuning β i m| := by
  rw [componentDetuning,abs_sub_comm]
  exact detuningThreshold_le_of_not_highResonantComponent β e h.1 h.2.1 (Or.inr rfl) h.2.2

def crossComponentBlock (β : TransversePhase) (e : ℝ) (i : Fin 5)
    (A : V →L[ℂ] V) (m : TransverseMode) : V →L[ℂ] V := by
  classical
  exact if crossComponent β e m (m - resonantShift i) then A else 0

theorem crossComponentBlock_norm_le (β : TransversePhase) (e : ℝ) (i : Fin 5)
    (A : V →L[ℂ] V) (m : TransverseMode) :
    ‖crossComponentBlock β e i A m‖ ≤ ‖A‖ := by
  unfold crossComponentBlock
  split <;> simp

def crossComponentDividedBlock (β : TransversePhase) (e : ℝ) (i : Fin 5)
    (A : V →L[ℂ] V) (m : TransverseMode) : V →L[ℂ] V :=
  ((componentDetuning β i m : ℂ)⁻¹) • crossComponentBlock β e i A m

theorem crossComponentDividedBlock_norm_le (β : TransversePhase) (e : ℝ) (i : Fin 5)
    (A : V →L[ℂ] V) (m : TransverseMode) :
    ‖crossComponentDividedBlock β e i A m‖ ≤ ‖A‖/(detuningThreshold i : ℝ) := by
  have hT : 0 < (detuningThreshold i : ℝ) := by exact_mod_cast detuningThreshold_pos i
  unfold crossComponentDividedBlock crossComponentBlock
  split
  · rename_i hm
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hT (abs_componentDetuning_ge β e i m hm)
  · simp only [smul_zero,norm_zero]
    exact div_nonneg (norm_nonneg _) hT.le

theorem componentDetuning_smul_divided (β : TransversePhase) (e : ℝ) (i : Fin 5)
    (A : V →L[ℂ] V) (m : TransverseMode) :
    (componentDetuning β i m : ℂ) • crossComponentDividedBlock β e i A m =
      crossComponentBlock β e i A m := by
  unfold crossComponentDividedBlock crossComponentBlock
  split
  · rename_i hm
    have hT : 0 < (detuningThreshold i : ℝ) := by exact_mod_cast detuningThreshold_pos i
    have hDet : componentDetuning β i m ≠ 0 :=
      abs_pos.mp (hT.trans_le (abs_componentDetuning_ge β e i m hm))
    have hCast : (componentDetuning β i m : ℂ) ≠ 0 := by exact_mod_cast hDet
    simp [smul_smul,hCast]
  · simp

end PeriodicAcoustic.Class59
