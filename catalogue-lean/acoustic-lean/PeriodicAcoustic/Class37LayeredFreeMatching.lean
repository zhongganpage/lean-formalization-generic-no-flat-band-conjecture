import PeriodicAcoustic.Class37LayeredAffineSpectrum

/-! Exact matching, with multiplicities, of the ordered free compression
spectrum and the retained diagonal entries. -/

noncomputable section

open Polynomial
open scoped BigOperators

namespace PeriodicAcoustic.Class37

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (b : HilbertBasis ι ℂ H) (S : Finset ι)

/-- An enumeration of the actual retained indices by the index type of
the ordered compression eigenvalues. -/
def compressionLabels : Fin (Module.finrank ℂ (EuclideanSpace ℂ S)) ≃ S :=
  (Fintype.equivFinOfCardEq (finrank_euclideanSpace (𝕜 := ℂ) (ι := S)).symm).symm

private theorem freeCompression_apply (d : ι → ℝ) (z : EuclideanSpace ℂ S) (i : S) :
    diagonalPlusBoundedCompression b S d 0 z i = (d i : ℂ)*z i := by
  change (d i : ℂ)*z i + b.repr ((0 : H →L[ℂ] H) (compressionSynthesis b S z)) i = _
  simp

private theorem charpoly_freeCompression (d : ι → ℝ) :
    (diagonalPlusBoundedCompression b S d 0).charpoly =
      ∏ i : S, (X-C (d i : ℂ)) := by
  classical
  let T := diagonalPlusBoundedCompression b S d 0
  let B := EuclideanSpace.basisFun S ℂ
  have hmat : T.toMatrix B.toBasis B.toBasis = Matrix.diagonal (fun i : S => (d i : ℂ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (diagonalPlusBoundedCompression b S d 0 (B j)) i =
      Matrix.diagonal (fun i : S => (d i : ℂ)) i j
    rw [freeCompression_apply,show B j = EuclideanSpace.single j 1 by exact EuclideanSpace.basisFun_apply S ℂ j,
      PiLp.single_apply,Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h]
  rw [← T.charpoly_toMatrix B.toBasis,hmat,Matrix.charpoly_diagonal]

/-- A free finite section has exactly the retained free energies, with
duplicates retained. The matching permutation may depend on the phase. -/
theorem exists_compressionEigenvalue_free_matching (d : ι → ℝ) :
    ∃ σ : Equiv.Perm (Fin (Module.finrank ℂ (EuclideanSpace ℂ S))), ∀ i,
      compressionEigenvalue b S d 0 LinearMap.IsSymmetric.zero i =
        d (compressionLabels S (σ i)) := by
  classical
  let n := Module.finrank ℂ (EuclideanSpace ℂ S)
  let A : Fin n ≃ S := compressionLabels S
  let f (i : Fin n) := d (A i)
  let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort f)
  let T := diagonalPlusBoundedCompression b S d 0
  let hT := diagonalPlusBoundedCompression_symmetric b S d 0 LinearMap.IsSymmetric.zero
  have hsort : Antitone (f ∘ σ) := by
    intro i j hij
    exact (Tuple.monotone_sort f) (Fin.rev_le_rev.mpr hij)
  have hpoly : T.charpoly = ∏ i : Fin n, (X-C (f (σ i) : ℂ)) := by
    rw [charpoly_freeCompression]
    exact (Equiv.prod_comp (σ.trans A) (fun i : S => X-C (d i : ℂ))).symm
  have hroots : T.charpoly.roots.map Complex.re =
      (List.ofFn (fun i : Fin n => f (σ i)) : Multiset ℝ) := by
    rw [hpoly,Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero])]
    simp [Function.comp_def]
  have hsorted := hT.sort_roots_charpoly_eq_eigenvalues (n := n) rfl
  change (T.charpoly.roots.map Complex.re).sort (· ≥ ·) = List.ofFn (hT.eigenvalues rfl) at hsorted
  rw [hroots,Multiset.coe_sort] at hsorted
  have hsorted' : (List.ofFn (fun i : Fin n => f (σ i))).mergeSort (fun a b => decide (a ≥ b)) =
      List.ofFn (fun i : Fin n => f (σ i)) := by
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq,← List.sortedGE_iff_pairwise]
    exact hsort.sortedGE_ofFn
  rw [hsorted'] at hsorted
  have he := List.ofFn_inj.mp hsorted
  exact ⟨σ,fun i => (congrFun he i).symm⟩

/-- Adding a bounded potential moves the sorted free energy at each
position by at most its physical operator norm. -/
theorem exists_compressionEigenvalue_bounded_free_matching
    (d : ι → ℝ) (V : H →L[ℂ] H) (hV : V.toLinearMap.IsSymmetric) :
    ∃ σ : Equiv.Perm (Fin (Module.finrank ℂ (EuclideanSpace ℂ S))), ∀ i,
      |compressionEigenvalue b S d V hV i-d (compressionLabels S (σ i))| ≤ ‖V‖ := by
  obtain ⟨σ,hσ⟩ := exists_compressionEigenvalue_free_matching b S d
  refine ⟨σ,fun i => ?_⟩
  rw [← hσ i]
  simpa only [sub_self,abs_zero,Finset.sum_const_zero,sub_zero,zero_add] using
    abs_compressionEigenvalue_sub_le b S d d 0 V LinearMap.IsSymmetric.zero hV i

end PeriodicAcoustic.Class37

