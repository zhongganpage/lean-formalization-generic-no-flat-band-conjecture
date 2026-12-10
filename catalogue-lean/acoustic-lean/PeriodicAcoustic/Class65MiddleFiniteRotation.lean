import PeriodicAcoustic.Class65MiddleHadamard
import PeriodicAcoustic.Class65MiddleExteriorForm
import PeriodicAcoustic.Class63FiniteLiftEntriesExact

/-! The eighth-phase source rows use the same finite four-row lift
as Class 63, at the corresponding transverse phase. -/

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59

def liftPhaseRow (r : MiddleWindowRow) : WindowRow where
  lower := (r.lowerHundredths : ℚ)/100
  upper := (r.upperHundredths : ℚ)/100
  β₁ := (r.phaseEighths.1 : ℚ)/8
  β₂ := (r.phaseEighths.2 : ℚ)/8
  core := 0
  next := 0
  liftSize := 0
  negativeCount := 0
  minusPivot := 0
  plusPivot := 0

theorem transverseEnergy_liftPhaseRow (r : MiddleWindowRow) (m : TransverseIndex) :
    transverseEnergy r.liftPhaseRow m = r.kineticEnergy m := by
  simp [transverseEnergy,WindowRow.transversePhase,liftPhaseRow,kineticEnergy]

abbrev RotationIndex (T : Finset TransverseIndex) := Bool × (Fin 4 × T)

def rotationIndexEquiv (T : Finset TransverseIndex) : RotationIndex T ≃ LiftRow × T :=
  (Equiv.prodAssoc Bool (Fin 4) T).symm

def liftMatrixInCopyOrder (r : MiddleWindowRow) (e : ℝ) (T : Finset TransverseIndex) :
    Matrix (RotationIndex T) (RotationIndex T) ℂ :=
  fun i j => finiteLiftOperator T r.liftPhaseRow e
    (finiteLiftCoordinateVector T (rotationIndexEquiv T j)) (rotationIndexEquiv T i)

theorem liftMatrixInCopyOrder_hadamard_apply_rat (r : MiddleWindowRow) (e : ℚ)
    (T : Finset TransverseIndex) (i j : RotationIndex T) :
    ((middleHadamard (α := Fin 4 × T)*r.liftMatrixInCopyOrder e T*
      middleHadamard (α := Fin 4 × T)) : Matrix (RotationIndex T) (RotationIndex T) ℂ) i j =
      r.exteriorMatrix e T (rotationIndexEquiv T i) (rotationIndexEquiv T j) := by
  let I := rotationIndexEquiv T i
  let J := rotationIndexEquiv T j
  rw [middleHadamard_congruence_entry]
  simp_rw [liftMatrixInCopyOrder,finiteLiftOperator_basis_entry]
  have hRot :
      (1/2 : ℂ)*∑ a : Bool, ∑ b : Bool,
        (hadamardSign i.1 a*hadamardSign b j.1 : ℚ)*
          (liftedFourierEntry r.liftPhaseRow e
            ((rotationIndexEquiv T (a,i.2)).1,(rotationIndexEquiv T (a,i.2)).2.val)
            ((rotationIndexEquiv T (b,j.2)).1,(rotationIndexEquiv T (b,j.2)).2.val)).toComplex =
        (rotatedLiftFourierEntry r.liftPhaseRow e (I.1,I.2.val) (J.1,J.2.val)).toComplex := by
    simp only [rotatedLiftFourierEntry,hadamardEntry,map_mul,map_sum,GaussianRat.toComplex_real,
      Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,I,J,rotationIndexEquiv,Equiv.prodAssoc_symm_apply]
  rw [hRot,rotatedLiftFourierEntry_eq,map_add]
  change (rotatedLiftPotential (I.2.val-J.2.val) I.1 J.1).toComplex +
    GaussianRat.toComplex (if (I.1,I.2.val) = (J.1,J.2.val) then
      QuadraticAlgebra.C (rotatedLiftFreeSign I.1*(transverseEnergyQ r.liftPhaseRow I.2.val-e)) else 0) =
      r.exteriorMatrix e T I J
  have hEq : (I.1,I.2.val) = (J.1,J.2.val) ↔ I = J := by
    constructor
    · intro h
      exact Prod.ext (congrArg (Prod.fst : LiftRow × TransverseIndex → LiftRow) h)
        (Subtype.ext (congrArg (Prod.snd : LiftRow × TransverseIndex → TransverseIndex) h))
    · exact congrArg (fun x : LiftRow × T => (x.1,x.2.val))
  by_cases h : I = J
  · simp only [exteriorMatrix,h,ite_true,GaussianRat.toComplex_real,
      ← Complex.ofReal_ratCast,Rat.cast_mul,Rat.cast_sub,transverseEnergyQ_cast,
      transverseEnergy_liftPhaseRow,Complex.ofReal_mul,Complex.ofReal_sub]
  · simp [exteriorMatrix,hEq,h]

theorem liftMatrixInCopyOrder_hadamard_apply (r : MiddleWindowRow) (e : ℝ)
    (T : Finset TransverseIndex) (i j : RotationIndex T) :
    ((middleHadamard (α := Fin 4 × T)*r.liftMatrixInCopyOrder e T*
      middleHadamard (α := Fin 4 × T)) : Matrix (RotationIndex T) (RotationIndex T) ℂ) i j =
      r.exteriorMatrix e T (rotationIndexEquiv T i) (rotationIndexEquiv T j) := by
  let lhs (x : ℝ) :=
    ((middleHadamard (α := Fin 4 × T)*r.liftMatrixInCopyOrder x T*
      middleHadamard (α := Fin 4 × T)) : Matrix (RotationIndex T) (RotationIndex T) ℂ) i j
  let rhs (x : ℝ) := r.exteriorMatrix x T (rotationIndexEquiv T i) (rotationIndexEquiv T j)
  have hLeft : Continuous lhs := by
    dsimp only [lhs]
    simp_rw [middleHadamard_congruence_entry,liftMatrixInCopyOrder,finiteLiftOperator_apply]
    fun_prop
  have hRight : Continuous rhs := by
    dsimp only [rhs,exteriorMatrix]
    split <;> fun_prop
  have hClosed : IsClosed {x | lhs x = rhs x} := isClosed_eq hLeft hRight
  have hRat : Set.range ((↑) : ℚ → ℝ) ⊆ {x | lhs x = rhs x} := by
    rintro x ⟨q,rfl⟩
    exact r.liftMatrixInCopyOrder_hadamard_apply_rat q T i j
  have he : e ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
    rw [Rat.denseRange_cast.closure_range]
    exact Set.mem_univ _
  exact closure_minimal hRat hClosed he

end PeriodicAcoustic.Class65.MiddleWindowRow
