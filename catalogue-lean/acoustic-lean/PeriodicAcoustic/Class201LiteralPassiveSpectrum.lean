import PeriodicAcoustic.ContinuousPotentialSpectrum
import PeriodicAcoustic.Class201LiteralPassiveProfile

/-! The physical passive multiplier in each active Fourier mode has
the spectral interval used in the Class 201 panel example. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

def class201PassiveModeProfile (c a b : ℝ) (m n : ℤ) : C(Cell, ℝ) :=
  ⟨fun x => passivePanelFree a b m n + class201PassivePotential c x,
    continuous_const.add (class201PassivePotential_continuous c)⟩

def class201PassiveModeOperator (c a b : ℝ) (m n : ℤ) : CellL2 →L[ℂ] CellL2 :=
  potentialOperator (class201PassiveModeProfile c a b m n)
    (continuous_boundedPotential (class201PassiveModeProfile c a b m n).continuous)

/-- The passive mode is precisely the free energy of the active labels
plus multiplication by the actual periodic scalar. -/
theorem class201PassiveModeOperator_eq (c a b : ℝ) (m n : ℤ) :
    class201PassiveModeOperator c a b m n =
      algebraMap ℝ (CellL2 →L[ℂ] CellL2) (passivePanelFree a b m n) +
        potentialOperator (class201PassivePotential c)
          (continuous_boundedPotential (class201PassivePotential_continuous c)) := by
  let E := passivePanelFree a b m n
  let V := class201PassivePotential c
  let hV := continuous_boundedPotential (class201PassivePotential_continuous c)
  ext u : 1
  apply Lp.ext
  simp only [Algebra.algebraMap_eq_smul_one, add_apply, smul_apply, one_apply_eq_self]
  change ∀ᵐ x : Cell ∂volume, class201PassiveModeOperator c a b m n u x =
    (E • u + potentialOperator V hV u) x
  filter_upwards [potentialOperator_ae (class201PassiveModeProfile c a b m n) _ u,
    potentialOperator_ae V hV u, Lp.coeFn_add (E • u) (potentialOperator V hV u), Lp.coeFn_smul E u]
    with x hMode hPot hAdd hScale
  rw [class201PassiveModeOperator, hMode, hAdd, Pi.add_apply, hPot, hScale, Pi.smul_apply, Complex.real_smul]
  change ((E + V x : ℝ) : ℂ) * u x = _
  rw [Complex.ofReal_add, add_mul]

/-- The union of the true real spectral intervals of the passive mode
operators is the exact normalized mode set of the source. -/
theorem class201PassiveModeSpectra_union (c a b : ℝ) :
    (⋃ m : ℤ, ⋃ n : ℤ, spectrum ℝ (class201PassiveModeOperator c a b m n)) =
      class201LiteralModeEnergies c a b := by
  simp_rw [class201PassiveModeOperator, realSpectrum_continuousPotential_eq_range]
  ext E
  simp only [mem_iUnion, mem_range]
  constructor
  · rintro ⟨m, n, x, rfl⟩
    exact ⟨m, n, x, rfl⟩
  · rintro ⟨m, n, x, rfl⟩
    exact ⟨m, n, x, rfl⟩

end PeriodicAcoustic
