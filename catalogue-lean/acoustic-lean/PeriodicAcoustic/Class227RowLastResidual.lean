import PeriodicAcoustic.Class227GridEntryBound
import PeriodicAcoustic.PackedGramResidual
import PeriodicAcoustic.Class227SparseRows

/-! The exact sparse last grid row at the negative Class 227 endpoint. -/

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace PeriodicAcoustic.Inertia.R159

def class227SignNegRowLastLiteral (j : Fin 1500) : ℤ × ℤ :=
  if j = 1298 then (85750, 0)
  else if j = 1378 then (0, 10500)
  else if j = 1379 then (-15750, 0)
  else if j = 1388 then (0, -10500)
  else if j = 1389 then (15750, 0)
  else if j = 1488 then (-6125, 0)
  else if j = 1489 then (-42875, 0)
  else if j = 1499 then (371250, 0)
  else (0, 0)

private def lastCornerSlot (a b c : Fin 3) : Fin 1500 :=
  ⟨100*(12+a.val) + 10*(7+b.val) + (7+c.val), by omega⟩

private theorem rowLastEnvelope_lastCornerSlot (j : Fin 1500)
    (h : class227CoordinateEnvelope (class227GridIndex 1499) (class227GridIndex j)) :
    ∃ a b c : Fin 3, lastCornerSlot a b c = j := by
  have h0 := (abs_le.mp (h 0)).2
  have h1 := (abs_le.mp (h 1)).2
  have h2 := (abs_le.mp (h 2)).2
  change (7 : ℤ) - (((j.val / 100 : ℕ) : ℤ) - 7) ≤ 2 at h0
  change (4 : ℤ) - ((((j.val % 100) / 10 : ℕ) : ℤ) - 5) ≤ 2 at h1
  change (4 : ℤ) - (((j.val % 10 : ℕ) : ℤ) - 5) ≤ 2 at h2
  refine ⟨⟨j.val / 100 - 12, by omega⟩, ⟨(j.val % 100) / 10 - 7, by omega⟩,
    ⟨j.val % 10 - 7, by omega⟩, Fin.ext ?_⟩
  change 100*(12+(j.val / 100-12)) + 10*(7+((j.val % 100) / 10-7)) + (7+(j.val % 10-7)) = j.val
  omega

private theorem rowLast_lastCornerSlot (a b c : Fin 3) :
    class227GridIntegerMatrix (-1) 1499 (lastCornerSlot a b c) =
      class227SignNegRowLastLiteral (lastCornerSlot a b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide +kernel

theorem class227SignNegRowLast_eq_literal (j : Fin 1500) :
    class227GridIntegerMatrix (-1) 1499 j = class227SignNegRowLastLiteral j := by
  by_cases h : class227CoordinateEnvelope (class227GridIndex 1499) (class227GridIndex j)
  · obtain ⟨a, b, c, rfl⟩ := rowLastEnvelope_lastCornerSlot j h
    exact rowLast_lastCornerSlot a b c
  · rw [class227GridIntegerMatrix_eq_zero_outside_envelope (-1) 1499 j h]
    unfold class227SignNegRowLastLiteral
    split_ifs <;> try rfl
    all_goals
      subst j
      exfalso
      apply h
      intro k
      fin_cases k <;> decide +kernel


end PeriodicAcoustic.Inertia.R159


/-! Literal packed-row benchmark for sign -1 of the Class 227 certificate. -/

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace C227PackedBenchmarkRow1499

private abbrev Digits := List (ℕ × ℤ × ℤ)

private def base : ℤ := 2^70

/-- Sparse Horner evaluation. Each gap is relative to the preceding position. -/
private def pack : Digits → ℤ × ℤ
  | [] => (0, 0)
  | (gap, re, im) :: tail =>
    let prev := pack tail
    let p := base^gap
    (p * (re + prev.1), p * (im + prev.2))

private def gram : List (ℤ × ℤ × Digits) → ℤ × ℤ
  | [] => (0, 0)
  | (a, b, col) :: tail =>
    let prod := pack col
    let prev := gram tail
    (a * prod.1 + b * prod.2 + prev.1, b * prod.1 - a * prod.2 + prev.2)

private def input : Digits := [(1298, 85750, 0), (80, 0, 10500), (1, -15750, 0), (9, 0, -10500), (1, 15750, 0), (99, -6125, 0), (1, -42875, 0), (10, 371250, 0)]

private def candidate : Digits := [(1298, 419076, 0), (80, 0, 6977572), (1, -484400, 0), (9, 0, -6977572), (1, 484400, 0), (99, 4248048, 0), (1, 9772420, 0), (10, -9371792, 0)]

private def rowColumns : List (ℤ × ℤ × Digits) := [
  (19963916, 0, [(1298, 4611989, 0), (80, 0, -564733), (1, -847100, 0), (9, 0, 564733), (1, 847100, 0), (99, -329428, 0), (1, -2305995, 0), (10, 19963916, 0)])
]

private def rowSize : ℕ := candidate.foldl (fun acc (_, re, im) => acc + re.natAbs + im.natAbs) 0

private def denominator : ℤ := 32768
private def shift : ℤ := 64
private def rowIndex : ℕ := 1499

private def packedResidual : ℤ × ℤ :=
  let a := pack input
  let g := gram rowColumns
  (denominator^2 * a.1 - g.1 - denominator^2 * shift * base^rowIndex,
    denominator^2 * a.2 - g.2)

theorem row_packed_exact : packedResidual = pack candidate := by decide +kernel

theorem row_size_exact : rowSize = 38735280 := by decide +kernel

theorem row_size_strict : rowSize < 68719476736 := by decide +kernel



open PeriodicAcoustic PeriodicAcoustic.Inertia.R159 PeriodicAcoustic.GaussianGramResidual
open scoped BigOperators

private def lastSupport : Finset (Fin 1500) := {1298, 1378, 1379, 1388, 1389, 1488, 1489, 1499}

private def lastFactorValue (j : Fin 1500) : ℤ × ℤ :=
  if j = 1298 then (4611989, 0)
  else if j = 1378 then (0, -564733)
  else if j = 1379 then (-847100, 0)
  else if j = 1388 then (0, 564733)
  else if j = 1389 then (847100, 0)
  else if j = 1488 then (-329428, 0)
  else if j = 1489 then (-2305995, 0)
  else if j = 1499 then (19963916, 0)
  else (0, 0)

/-- Only this column of the negative-sign replay contributes in row 1499. -/
def lastFactor : Matrix (Fin 1500) (Fin 1) (ℤ × ℤ) := fun j _ => lastFactorValue j

private def lastResidualValue (j : Fin 1500) : ℤ × ℤ :=
  if j = 1298 then (419076, 0)
  else if j = 1378 then (0, 6977572)
  else if j = 1379 then (-484400, 0)
  else if j = 1388 then (0, -6977572)
  else if j = 1389 then (484400, 0)
  else if j = 1488 then (4248048, 0)
  else if j = 1489 then (9772420, 0)
  else if j = 1499 then (-9371792, 0)
  else (0, 0)

private theorem lastData_eq_zero_of_not_mem (j : Fin 1500) (hj : j ∉ lastSupport) :
    class227SignNegRowLastLiteral j = (0, 0) ∧ lastFactorValue j = (0, 0) ∧
      lastResidualValue j = (0, 0) := by
  simp only [lastSupport, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rcases hj with ⟨h1298, h1378, h1379, h1388, h1389, h1488, h1489, h1499⟩
  simp [class227SignNegRowLastLiteral, lastFactorValue, lastResidualValue, h1298, h1378,
    h1379, h1388, h1389, h1488, h1489, h1499]

private theorem lastPack_restrict (f : Fin 1500 → ℤ × ℤ) (hf : ∀ j ∉ lastSupport, f j = (0, 0))
    (component : ℤ × ℤ → ℤ) (hzero : component (0, 0) = 0) :
    signedHornerPackFin base (fun j => component (f j)) =
      ∑ j ∈ lastSupport, component (f j) * base^j.val := by
  rw [signedHornerPackFin_eq_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  rw [hf j hj, hzero, zero_mul]

theorem rowLast_actual_matrix_packs :
    (signedHornerPackFin base (fun j => (class227GridIntegerMatrix (-1) 1499 j).1),
      signedHornerPackFin base (fun j => (class227GridIntegerMatrix (-1) 1499 j).2)) = pack input := by
  simp_rw [class227SignNegRowLast_eq_literal]
  rw [lastPack_restrict _ (fun j hj => (lastData_eq_zero_of_not_mem j hj).1) Prod.fst rfl,
    lastPack_restrict _ (fun j hj => (lastData_eq_zero_of_not_mem j hj).1) Prod.snd rfl]
  decide +kernel

private def factorDigits : Digits :=
  [(1298, 4611989, 0), (80, 0, -564733), (1, -847100, 0), (9, 0, 564733),
    (1, 847100, 0), (99, -329428, 0), (1, -2305995, 0), (10, 19963916, 0)]

private theorem lastFactorPacks :
    (signedHornerPackFin base (fun j => (lastFactor j 0).1),
      signedHornerPackFin base (fun j => (lastFactor j 0).2)) = pack factorDigits := by
  change (signedHornerPackFin base (fun j => (lastFactorValue j).1),
    signedHornerPackFin base (fun j => (lastFactorValue j).2)) = _
  rw [lastPack_restrict _ (fun j hj => (lastData_eq_zero_of_not_mem j hj).2.1) Prod.fst rfl,
    lastPack_restrict _ (fun j hj => (lastData_eq_zero_of_not_mem j hj).2.1) Prod.snd rfl]
  decide +kernel

private theorem lastCandidatePacks :
    (signedHornerPackFin base (fun j => (lastResidualValue j).1),
      signedHornerPackFin base (fun j => (lastResidualValue j).2)) = pack candidate := by
  rw [lastPack_restrict _ (fun j hj => (lastData_eq_zero_of_not_mem j hj).2.2) Prod.fst rfl,
    lastPack_restrict _ (fun j hj => (lastData_eq_zero_of_not_mem j hj).2.2) Prod.snd rfl]
  decide +kernel

private theorem lastActualPackedResidual :
    (packedRealRow (class227GridIntegerMatrix (-1)) lastFactor base denominator shift 1499,
     packedImagRow (class227GridIntegerMatrix (-1)) lastFactor base denominator 1499) = packedResidual := by
  have haR := congrArg Prod.fst rowLast_actual_matrix_packs
  have haI := congrArg Prod.snd rowLast_actual_matrix_packs
  have hfR := congrArg Prod.fst lastFactorPacks
  have hfI := congrArg Prod.snd lastFactorPacks
  dsimp only at haR haI hfR hfI
  apply Prod.ext
  · change packedRealRow (class227GridIntegerMatrix (-1)) lastFactor base denominator shift 1499 = _
    rw [packedRealRow, Fin.sum_univ_one, haR, hfR, hfI]
    simp [packedResidual, gram, rowColumns, factorDigits, lastFactor, lastFactorValue, rowIndex]
  · change packedImagRow (class227GridIntegerMatrix (-1)) lastFactor base denominator 1499 = _
    rw [packedImagRow, Fin.sum_univ_one, haI, hfR, hfI]
    simp [packedResidual, gram, rowColumns, factorDigits, lastFactor, lastFactorValue]

private theorem lastResidualDataRowSize : residualDataRowSize lastResidualValue = 38735280 := by
  unfold residualDataRowSize
  rw [← Finset.sum_subset (Finset.subset_univ lastSupport)
    (fun j _ hj => by simp only [(lastData_eq_zero_of_not_mem j hj).2.2, Int.natAbs_zero, zero_add])]
  decide +kernel

/-- Exact row sum for the negative-sign last grid row with the literal
rounded Gram contribution of that row. -/
theorem rowLast_actual_residualRowSize :
    residualRowSize (class227GridIntegerMatrix (-1)) lastFactor 32768 64 1499 = 38735280 := by
  let a := class227GridIntegerMatrix (-1)
  have he : (residualDataRowSize lastResidualValue : ℤ) < (32768 : ℤ)^2*64 := by
    rw [lastResidualDataRowSize]
    decide +kernel
  have hL (j : Fin 1500) (k : Fin 1) :
      |(lastFactor j k).1| ≤ (2 : ℤ)^26 ∧ |(lastFactor j k).2| ≤ (2 : ℤ)^26 := by
    unfold lastFactor lastFactorValue
    split_ifs <;> norm_num
  have hSmall := residual_entry_difference_abs_lt_pow70 a lastFactor 32768 64 1499 lastResidualValue
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun j => class227GridIntegerMatrix_entry_bounds (-1) (by norm_num) 1499 j) hL he
  have hp := lastActualPackedResidual.trans (row_packed_exact.trans lastCandidatePacks.symm)
  have hR := congrArg Prod.fst hp
  have hI := congrArg Prod.snd hp
  dsimp only at hR hI
  have hEq := residual_row_eq_of_packed a lastFactor (2^70) 32768 64 1499 lastResidualValue
    (by norm_num) (fun j => (hSmall j).1) (fun j => (hSmall j).2) hR hI
  change residualRowSize a lastFactor 32768 64 1499 = _
  unfold residualRowSize
  simp_rw [hEq]
  exact lastResidualDataRowSize

theorem rowLast_actual_residualRowSize_strict :
    (residualRowSize (class227GridIntegerMatrix (-1)) lastFactor 32768 64 1499 : ℤ) < (32768 : ℤ)^2*64 := by
  rw [rowLast_actual_residualRowSize]
  decide +kernel


end C227PackedBenchmarkRow1499

