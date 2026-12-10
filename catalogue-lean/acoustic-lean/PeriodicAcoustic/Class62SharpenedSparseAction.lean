import PeriodicAcoustic.Class62SharpenedHashSemantics

/-! The integer row response after adding the rounded high coefficients.
Different horizontal shifts remain separate terms in the final row sum. -/

namespace PeriodicAcoustic.Class62

def appendRoundedHighCoefficient (R : DetuningSparseRows) (k : EncodedLaurentKey)
    (z : GaussianRat) : DetuningSparseRows :=
  let v := sharpenedRoundedModulus z
  if v = 0 then R else R.modify k.1 ((k.2.1,v) :: ·)

def appendRoundedHighCoefficients (R : DetuningSparseRows) (Y : SharpenedCoefficients) :
    DetuningSparseRows :=
  Y.fold appendRoundedHighCoefficient R

private theorem rowFold_eq_sum (L : List (ℕ × ℕ)) (x : Array ℕ) (a : ℕ) :
    L.foldl (fun s p => s + p.2 * x.getD p.1 0) a =
      a + (L.map fun p => p.2 * x.getD p.1 0).sum := by
  induction L generalizing a with
  | nil => simp
  | cons p L ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

theorem rowResponse_eq_sum (R : DetuningSparseRows) (x : Array ℕ) (i : ℕ) :
    rowResponse R x i = ((R.getD i []).map fun p => p.2 * x.getD p.1 0).sum := by
  unfold rowResponse
  rw [rowFold_eq_sum, zero_add]

theorem appendRoundedHighCoefficient_size (R : DetuningSparseRows) (k : EncodedLaurentKey)
    (z : GaussianRat) : (appendRoundedHighCoefficient R k z).size = R.size := by
  by_cases hv : sharpenedRoundedModulus z = 0 <;> simp [appendRoundedHighCoefficient, hv]

private theorem rowResponse_appendRoundedHighCoefficient (R : DetuningSparseRows) (x : Array ℕ)
    (i : ℕ) (hi : i < R.size) (k : EncodedLaurentKey) (z : GaussianRat) :
    rowResponse (appendRoundedHighCoefficient R k z) x i =
      rowResponse R x i +
        if k.1 = i then sharpenedRoundedModulus z * x.getD k.2.1 0 else 0 := by
  unfold appendRoundedHighCoefficient
  by_cases hv : sharpenedRoundedModulus z = 0
  · simp [hv]
  rw [ite_eq_right hv, rowResponse_eq_sum, rowResponse_eq_sum, Array.getD_eq_getD_getElem?,
    Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hk : k.1 = i
  · simp [hk, hi, add_comm]
  · simp [hk]

/-- The exact value read by the checker is the preceding low row response
plus one contribution for each rounded coefficient whose output is that row. -/
theorem rowResponse_appendRoundedHighCoefficients (R : DetuningSparseRows) (Y : SharpenedCoefficients)
    (x : Array ℕ) (i : ℕ) (hi : i < R.size) :
    rowResponse (appendRoundedHighCoefficients R Y) x i =
      rowResponse R x i +
        (Y.toList.map (fun (k,z) => if k.1 = i then sharpenedRoundedModulus z * x.getD k.2.1 0
          else 0)).sum := by
  unfold appendRoundedHighCoefficients
  rw [Std.HashMap.fold_eq_foldl_toList]
  generalize Y.toList = L
  induction L generalizing R with
  | nil => simp
  | cons p L ih =>
      rcases p with ⟨k,z⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h' : i < (appendRoundedHighCoefficient R k z).size := by
        rwa [appendRoundedHighCoefficient_size]
      rw [ih _ h', rowResponse_appendRoundedHighCoefficient R x i hi k z, add_assoc]

/-- The high fold in the archived sparse generator uses the verified
physical coefficient table and the same one-time modulus rounding. -/
theorem sharpenedSparseRows_eq_appendRoundedHighCoefficients (g : DetuningGrid) :
    ∃ Rlow : DetuningSparseRows,
      sharpenedSparseRows g =
        appendRoundedHighCoefficients Rlow (sharpenedCommutatorCoefficients g) := by
  unfold sharpenedSparseRows appendRoundedHighCoefficients
  simp only [Id.run_bind, Id.run_pure]
  exact ⟨_, rfl⟩

end PeriodicAcoustic.Class62

