import PeriodicAcoustic.Class63FixedPivotColumn208

/-! A pivot whose exterior coefficients vanish has no Gram correction in
its source row or column. -/

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay

theorem prunedExteriorCoeffs_card_eq_source (r : WindowRow) (I : FiniteLiftIndex r) :
    (prunedExteriorCoeffs liftCoefficientTable r I).card =
      (((incidentExteriorLabels (transverseDisk r) I.2).product Finset.univ).filter fun p =>
        liftedPotentialCoefficient (I.2-p.1) I.1 p.2 ≠ 0).card := by
  let attach : (TransverseIndex × LiftRow) ↪ (TransverseIndex × LiftRow) × GaussianRat :=
    ⟨fun p => (p,coefficientFromTable liftCoefficientTable (I.2-p.1) I.1 p.2),
      fun _ _ h => congrArg Prod.fst h⟩
  change ((((incidentExteriorLabels (transverseDisk r) I.2).product Finset.univ).filter fun p =>
    coefficientFromTable liftCoefficientTable (I.2-p.1) I.1 p.2 ≠ 0).map attach).card = _
  rw [Finset.card_map]
  simp_rw [coefficientFromTable_exact]

def interiorFixedLiftColumn208 (r : WindowRow) (upper : Bool) (I J : FiniteLiftIndex r) :
    DyadicComplexRect :=
  let z := star (liftedPotentialCoefficient (I.2-J.2) I.1 J.1 +
    (if liftFreeEdge I J then QuadraticAlgebra.C (r.midpoint-transverseEnergyQ r I.2) else 0) +
    QuadraticAlgebra.C (if upper then (1 : ℚ) else -1) *
      (if I = J then QuadraticAlgebra.C r.radius else 0))
  Dyadic208.encloseComplex (z.re,z.im)

theorem fixedLiftColumn208_eq_of_emptyExterior (r : WindowRow) (upper : Bool)
    (I J : FiniteLiftIndex r) (h : prunedExteriorCoeffs liftCoefficientTable r I = ∅) :
    fixedLiftColumn208 r upper I J = interiorFixedLiftColumn208 r upper I J := by
  change (let z := star (coefficientFromTable liftCoefficientTable (I.2-J.2) I.1 J.1 +
    (if liftFreeEdge I J then QuadraticAlgebra.C (r.midpoint-transverseEnergyQ r I.2) else 0) +
    QuadraticAlgebra.C (if upper then (1 : ℚ) else -1) *
      ((if I = J then QuadraticAlgebra.C r.radius else 0) + QuadraticAlgebra.C r.exteriorInverseBound *
        prunedExteriorGram liftCoefficientTable (prunedExteriorCoeffs liftCoefficientTable r I) J))
    Dyadic208.encloseComplex (z.re,z.im)) = _
  simp only [h,prunedExteriorGram,Finset.sum_empty,mul_zero,add_zero,coefficientFromTable_exact,
    interiorFixedLiftColumn208]

theorem presetInitial208_lookup_of_emptyExterior (i : Fin 7) (upper : Bool)
    (a b : Fin (windowRow i).liftSize) (hba : b.val ≤ a.val)
    (h : prunedExteriorCoeffs liftCoefficientTable (windowRow i) (presetLiftLabel i b) = ∅) :
    lookup (presetInitial208 i upper) a.val b.val =
      interiorFixedLiftColumn208 (windowRow i) upper (presetLiftLabel i b) (presetLiftLabel i a) := by
  rw [presetInitial208_lookup_exact i upper a b hba,← fixedLiftColumn208_eq,
    fixedLiftColumn208_eq_of_emptyExterior _ _ _ _ h]

end PeriodicAcoustic.Class63
