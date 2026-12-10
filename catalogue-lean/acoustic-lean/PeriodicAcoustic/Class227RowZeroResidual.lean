import PeriodicAcoustic.SignedHornerPacking
import PeriodicAcoustic.Class227SparseRows

/-! The exact sparse first row at the positive Class 227 endpoint. -/

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace PeriodicAcoustic.Inertia.R159

def class227SignPosRowZeroLiteral (j : Fin 1500) : ℤ × ℤ :=
  if j = 0 then (371250, 0)
  else if j = 10 then (-42875, 0)
  else if j = 11 then (-6125, 0)
  else if j = 110 then (15750, 0)
  else if j = 111 then (0, 10500)
  else if j = 120 then (-15750, 0)
  else if j = 121 then (0, -10500)
  else if j = 201 then (85750, 0)
  else (0, 0)

private def cornerSlot (a b c : Fin 3) : Fin 1500 :=
  ⟨100 * a.val + 10 * b.val + c.val, by omega⟩

private theorem rowZeroEnvelope_cornerSlot (j : Fin 1500)
    (h : class227CoordinateEnvelope (class227GridIndex 0) (class227GridIndex j)) :
    ∃ a b c : Fin 3, cornerSlot a b c = j := by
  have h0 := (abs_le.mp (h 0)).1
  have h1 := (abs_le.mp (h 1)).1
  have h2 := (abs_le.mp (h 2)).1
  change -(2 : ℤ) ≤ -7 - (((j.val / 100 : ℕ) : ℤ) - 7) at h0
  change -(2 : ℤ) ≤ -5 - ((((j.val % 100) / 10 : ℕ) : ℤ) - 5) at h1
  change -(2 : ℤ) ≤ -5 - (((j.val % 10 : ℕ) : ℤ) - 5) at h2
  refine ⟨⟨j.val / 100, by omega⟩, ⟨(j.val % 100) / 10, by omega⟩,
    ⟨j.val % 10, by omega⟩, Fin.ext ?_⟩
  change 100 * (j.val / 100) + 10 * ((j.val % 100) / 10) + j.val % 10 = j.val
  omega

private theorem rowZero_cornerSlot (a b c : Fin 3) :
    class227GridIntegerMatrix 1 0 (cornerSlot a b c) = class227SignPosRowZeroLiteral (cornerSlot a b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide +kernel

/-- Only the 27 slots in the stencil envelope need explicit evaluation. -/
theorem class227SignPosRowZero_eq_literal (j : Fin 1500) :
    class227GridIntegerMatrix 1 0 j = class227SignPosRowZeroLiteral j := by
  by_cases h : class227CoordinateEnvelope (class227GridIndex 0) (class227GridIndex j)
  · obtain ⟨a, b, c, rfl⟩ := rowZeroEnvelope_cornerSlot j h
    exact rowZero_cornerSlot a b c
  · rw [class227GridIntegerMatrix_eq_zero_outside_envelope 1 0 j h]
    unfold class227SignPosRowZeroLiteral
    split_ifs <;> try rfl
    all_goals
      subst j
      exfalso
      apply h
      intro k
      fin_cases k <;> decide +kernel


end PeriodicAcoustic.Inertia.R159


/-! Literal packed-row benchmark for the positive sign of the Class 227 certificate. -/

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace C227PackedBenchmark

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

private def input : Digits := [(0, 371250, 0), (10, -42875, 0), (1, -6125, 0), (99, 15750, 0), (1, 0, 10500), (9, -15750, 0), (1, 0, -10500), (80, 85750, 0)]

private def candidate : Digits := [(0, -9371792, 0), (10, 9772420, 0), (1, 4248048, 0), (99, 484400, 0), (1, 0, 6977572), (9, -484400, 0), (1, 0, -6977572), (80, 419076, 0)]

private def rowColumns : List (ℤ × ℤ × Digits) := [
  (19963916, 0, [(0, 19963916, 0), (10, -2305995, 0), (1, -329428, 0), (99, 847100, 0), (1, 0, -564733), (9, -847100, 0), (1, 0, 564733), (80, 4611989, 0)])
]

private def rowSize : ℕ := candidate.foldl (fun acc (_, re, im) => acc + re.natAbs + im.natAbs) 0

private def denominator : ℤ := 32768
private def shift : ℤ := 64
private def rowIndex : ℕ := 0

private def packedResidual : ℤ × ℤ :=
  let a := pack input
  let g := gram rowColumns
  (denominator^2 * a.1 - g.1 - denominator^2 * shift * base^rowIndex,
    denominator^2 * a.2 - g.2)

theorem row_packed_exact : packedResidual = pack candidate := by decide +kernel

theorem row_size_exact : rowSize = 38735280 := by decide +kernel

theorem row_size_strict : rowSize < 68719476736 := by decide +kernel



open PeriodicAcoustic PeriodicAcoustic.Inertia.R159
open scoped BigOperators

private def rowZeroSupport : Finset (Fin 1500) := {0, 10, 11, 110, 111, 120, 121, 201}

private theorem rowZeroLiteral_eq_zero_of_not_mem (j : Fin 1500) (hj : j ∉ rowZeroSupport) :
    class227SignPosRowZeroLiteral j = (0, 0) := by
  simp only [rowZeroSupport, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rcases hj with ⟨h0, h10, h11, h110, h111, h120, h121, h201⟩
  simp only [class227SignPosRowZeroLiteral, ite_eq_right h0, ite_eq_right h10, ite_eq_right h11,
    ite_eq_right h110, ite_eq_right h111, ite_eq_right h120, ite_eq_right h121, ite_eq_right h201]

private theorem rowZeroPack_restrict (component : ℤ × ℤ → ℤ) (hzero : component (0, 0) = 0) :
    signedHornerPackFin base (fun j => component (class227GridIntegerMatrix 1 0 j)) =
      ∑ j ∈ rowZeroSupport, component (class227SignPosRowZeroLiteral j) * base^j.val := by
  rw [signedHornerPackFin_eq_sum]
  simp_rw [class227SignPosRowZero_eq_literal]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  rw [rowZeroLiteral_eq_zero_of_not_mem j hj, hzero, zero_mul]

/-- The literal benchmark input is exactly the packed sign-positive Class 227 first row. -/
theorem rowZero_actual_matrix_packs :
    (signedHornerPackFin base (fun j => (class227GridIntegerMatrix 1 0 j).1),
      signedHornerPackFin base (fun j => (class227GridIntegerMatrix 1 0 j).2)) = pack input := by
  rw [rowZeroPack_restrict Prod.fst rfl, rowZeroPack_restrict Prod.snd rfl]
  decide +kernel

/-- The two checked residual integers use the actual Class 227 input row. -/
theorem rowZero_actual_packed_residual :
    (denominator^2 * signedHornerPackFin base (fun j => (class227GridIntegerMatrix 1 0 j).1) -
        (gram rowColumns).1 - denominator^2 * shift * base^rowIndex,
      denominator^2 * signedHornerPackFin base (fun j => (class227GridIntegerMatrix 1 0 j).2) -
        (gram rowColumns).2) = pack candidate := by
  have hR := congrArg Prod.fst rowZero_actual_matrix_packs
  have hI := congrArg Prod.snd rowZero_actual_matrix_packs
  change signedHornerPackFin base (fun j => (class227GridIntegerMatrix 1 0 j).1) = (pack input).1 at hR
  change signedHornerPackFin base (fun j => (class227GridIntegerMatrix 1 0 j).2) = (pack input).2 at hI
  rw [hR, hI]
  exact row_packed_exact


end C227PackedBenchmark

