import PeriodicAcoustic.Class59FourierBlockShift
import PeriodicAcoustic.Class59PhysicalKernelEndpoint
import PeriodicAcoustic.Class43ShiftedSectors

/-! The finite reflected axial blocks in Class 59, represented by their
actual transverse Fourier coefficients and physical pair norms. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ENNReal InnerProductSpace

namespace PeriodicAcoustic.Class59

attribute [local instance] circleHaarMeasureSpace

private theorem row_summable (r : ℤ) (f : CellL2) :
    Summable fun m : TransverseMode => ‖mFourierCoeff f (Fin.cons r m)‖^2 :=
  (hasSum_sq_mFourierCoeff f).summable.comp_injective
    (fun _ _ h => by simpa only [Fin.tail_cons] using congrArg Fin.tail h)

private def rowEquiv (r : ℤ) : TransverseMode ≃ {n : Index // n 0 = r} where
  toFun m := ⟨Fin.cons r m,Fin.cons_zero _ _⟩
  invFun n := Fin.tail n.1
  left_inv m := by
    funext j
    exact @Fin.cons_succ 2 (fun _ : Fin 3 => ℤ) r m j
  right_inv n := Subtype.ext
    ((congrArg (fun a => Fin.cons a (Fin.tail n.1)) n.property.symm).trans (Fin.cons_self_tail n.1))

/-- Parseval on one actual physical axial slice and its transverse modes. -/
theorem physicalAxialRow_norm_sq (r : ℤ) (f : CellL2) :
    ‖axialL2Projection r f‖^2 = ∑' m : TransverseMode, ‖mFourierCoeff f (Fin.cons r m)‖^2 := by
  have hs : HasSum (fun n => ‖mFourierCoeff (axialL2Projection r f) n‖^2)
      (‖axialL2Projection r f‖^2) := by
    rw [← mass_eq_norm,mass_fourierCoeff]
    exact hasSum_sq_mFourierCoeff _
  calc
    _ = ∑' n, ‖mFourierCoeff (axialL2Projection r f) n‖^2 := hs.tsum_eq.symm
    _ = ∑' n : {n : Index | n 0 = r}, ‖mFourierCoeff f n.1‖^2 := by
      rw [tsum_subtype {n : Index | n 0 = r} (fun n => ‖mFourierCoeff f n‖^2)]
      apply tsum_congr
      intro n
      by_cases hn : n 0 = r <;> simp [axialL2Projection_coeff,Set.indicator,hn]
    _ = _ := by
      have h := (rowEquiv r).tsum_eq (fun n => ‖mFourierCoeff f n.1‖^2)
      change (∑' m : TransverseMode, ‖mFourierCoeff f (Fin.cons r m)‖^2) = _ at h
      exact h.symm

private def axialBlockCoeff {ι : Type*} [Fintype ι] (rows : ι → ℤ) (f : CellL2)
    (m : TransverseMode) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => mFourierCoeff f (Fin.cons (rows i) m))

private theorem axialBlockCoeff_hasSum {ι : Type*} [Fintype ι] (rows : ι → ℤ) (f : CellL2) :
    HasSum (fun m => ‖axialBlockCoeff rows f m‖^2) (∑ i, ‖axialL2Projection (rows i) f‖^2) := by
  simp only [EuclideanSpace.norm_sq_eq,axialBlockCoeff,physicalAxialRow_norm_sq]
  apply hasSum_sum
  intro i _
  exact (row_summable (rows i) f).hasSum

/-- The transverse block sequence of any finite list of physical axial rows. -/
def physicalAxialBlockFourier {ι : Type*} [Fintype ι] (rows : ι → ℤ) (f : CellL2) :
    TransverseBlockL2 (EuclideanSpace ℂ ι) :=
  ⟨axialBlockCoeff rows f,memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (axialBlockCoeff_hasSum rows f).summable)⟩

@[simp] theorem physicalAxialBlockFourier_apply {ι : Type*} [Fintype ι] (rows : ι → ℤ)
    (f : CellL2) (m : TransverseMode) (i : ι) :
    physicalAxialBlockFourier rows f m i = mFourierCoeff f (Fin.cons (rows i) m) := rfl

theorem physicalAxialBlockFourier_norm_sq {ι : Type*} [Fintype ι] (rows : ι → ℤ) (f : CellL2) :
    ‖physicalAxialBlockFourier rows f‖^2 = ∑ i, ‖axialL2Projection (rows i) f‖^2 :=
  (transverseBlock_norm_sq _).trans (axialBlockCoeff_hasSum rows f).tsum_eq

/-- In each reflected pair the nonnegative row is followed by its reflection
about the offset half phase. -/
def reflectedRow {n : ℕ} (j : Fin n) (s : Bool) : ℤ :=
  if s then -1-(j.val : ℤ) else (j.val : ℤ)

theorem physicalReflectedPairFourier_norm (f : CellL2) (j : Fin 6) :
    ‖physicalAxialBlockFourier (reflectedRow j) f‖ = axialPairNorm f j := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  change ‖physicalAxialBlockFourier (reflectedRow j) f‖^2 = axialPairNorm f j^2
  rw [physicalAxialBlockFourier_norm_sq,axialPairNorm_sq,Fintype.sum_bool]
  simp [reflectedRow,add_comm]

def retainedPhysicalFourier (f : CellL2) :
    TransverseBlockL2 (EuclideanSpace ℂ (Fin 4 × Bool)) :=
  physicalAxialBlockFourier (fun i => reflectedRow i.1 i.2) f

theorem retainedPhysicalFourier_norm_sq (f : CellL2) :
    ‖retainedPhysicalFourier f‖^2 = ∑ j : Fin 4, axialPairNorm f (j.castAdd 2)^2 := by
  rw [retainedPhysicalFourier,physicalAxialBlockFourier_norm_sq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool,axialPairNorm_sq]
  simp [reflectedRow,add_comm]

end PeriodicAcoustic.Class59
