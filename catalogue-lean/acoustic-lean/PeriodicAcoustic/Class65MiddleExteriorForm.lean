import PeriodicAcoustic.Class65MiddleExteriorTargets

/-! Exact signed coercivity for every finite exterior compression of
the rotated source annulus. The diagonal exterior weight is uniform
under truncation. -/

noncomputable section

open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class65

open Class63 Class59

namespace MiddleWindowRow

def exteriorMatrix (r : MiddleWindowRow) (e : ℝ) (T : Finset TransverseIndex) :
    Matrix (LiftRow × T) (LiftRow × T) ℂ :=
  fun I J => (rotatedLiftPotential (I.2.val-J.2.val) I.1 J.1).toComplex +
    if I = J then (((rotatedLiftFreeSign I.1 : ℝ)*(r.kineticEnergy I.2.val-e) : ℝ) : ℂ) else 0

theorem exteriorMatrix_isHermitian (r : MiddleWindowRow) (e : ℝ) (T : Finset TransverseIndex) :
    (r.exteriorMatrix e T).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro I J
  change conj (r.exteriorMatrix e T J I) = r.exteriorMatrix e T I J
  simp only [exteriorMatrix,map_add]
  rw [show J.2.val-I.2.val = -(I.2.val-J.2.val) by abel,rotatedLiftPotential_neg,Complex.conj_conj]
  by_cases h : I = J
  · subst J
    simp [Complex.conj_ofReal]
  · simp [h,Ne.symm h]

def exteriorPairCap (T : Finset TransverseIndex) : Matrix (LiftRow × T) (LiftRow × T) ℝ :=
  fun I J => (gaussianCoefficientAbsBound (rotatedLiftPotential (I.2.val-J.2.val) I.1 J.1) : ℝ)

theorem exteriorPairCap_nonneg (T : Finset TransverseIndex) (I J : LiftRow × T) :
    0 ≤ exteriorPairCap T I J := by
  unfold exteriorPairCap gaussianCoefficientAbsBound
  positivity

theorem exteriorPairCap_symm (T : Finset TransverseIndex) (I J : LiftRow × T) :
    exteriorPairCap T I J = exteriorPairCap T J I := by
  have h :
      (rotatedLiftPotential (J.2.val-I.2.val) J.1 I.1).toComplex =
        conj ((rotatedLiftPotential (I.2.val-J.2.val) I.1 J.1).toComplex) := by
    rw [show J.2.val-I.2.val = -(I.2.val-J.2.val) by abel,rotatedLiftPotential_neg]
  have hRe := congrArg Complex.re h
  have hIm := congrArg Complex.im h
  simp only [Complex.conj_re,Complex.conj_im,GaussianRat.toComplex_eq] at hRe hIm
  simp only [exteriorPairCap,gaussianCoefficientAbsBound,Rat.cast_add,Rat.cast_abs]
  rw [hRe,hIm,abs_neg]

def exteriorSign (r : MiddleWindowRow) (T : Finset TransverseIndex) (I : LiftRow × T) : ℝ :=
  r.liftRowSignature I.2.val I.1

theorem sameSignOffdiag_eq_laurent (r : MiddleWindowRow) (F T : Finset TransverseIndex)
    (hDisj : Disjoint F T) (I : LiftRow × T) (j : LiftRow) (n : T) :
    sameSignOffdiag (r.exteriorSign T) (exteriorPairCap T) I (j,n) =
      (r.sameSignLaurentCap F I.2.val (I.2.val-n.val) I.1 j : ℝ) := by
  have hn : n.val ∉ F := fun hm => (Finset.disjoint_left.mp hDisj) hm n.prop
  have hOff : I ≠ (j,n) ↔ I.1 ≠ j ∨ I.2.val-n.val ≠ 0 := by
    constructor
    · intro h
      by_cases hCopy : I.1 = j
      · exact Or.inr (fun hDiff => h (Prod.ext hCopy (Subtype.ext (sub_eq_zero.mp hDiff))))
      · exact Or.inl hCopy
    · rintro (hCopy|hDiff) hEq
      · exact hCopy (congrArg Prod.fst hEq)
      · exact hDiff (sub_eq_zero.mpr (congrArg (fun P : LiftRow × T => P.2.val) hEq))
  unfold sameSignOffdiag sameSignLaurentCap exteriorSign
  rw [show I.2.val-(I.2.val-n.val) = n.val by abel]
  simp only [hOff,hn,Int.cast_inj,not_false_eq_true,true_and,exteriorPairCap]
  split <;> simp_all only [Rat.cast_zero]

theorem exteriorWeight_le_rowGap (r : MiddleWindowRow) (e : ℝ)
    (F T : Finset TransverseIndex) (hDisj : Disjoint F T) (he : e ∈ r.energies)
    (I : LiftRow × T) :
    (r.exteriorWeight F I.2.val I.1 : ℝ) ≤
      r.exteriorSign T I*(r.exteriorMatrix e T I I).re -
        ∑ J, sameSignOffdiag (r.exteriorSign T) (exteriorPairCap T) I J := by
  have hRows (j : LiftRow) :
      (∑ n : T, sameSignOffdiag (r.exteriorSign T) (exteriorPairCap T) I (j,n)) ≤
      ∑ q ∈ liftFrequencyBox, (r.sameSignLaurentCap F I.2.val q I.1 j : ℝ) := by
    simp_rw [r.sameSignOffdiag_eq_laurent F T hDisj I j]
    have hAttach : (Finset.univ : Finset T) = T.attach := by ext; simp
    have hT :
        (∑ n ∈ T.attach, (r.sameSignLaurentCap F I.2.val (I.2.val-n.val) I.1 j : ℝ)) =
          ∑ n ∈ T, (r.sameSignLaurentCap F I.2.val (I.2.val-n) I.1 j : ℝ) :=
      Finset.sum_attach T (fun n : TransverseIndex =>
        (r.sameSignLaurentCap F I.2.val (I.2.val-n) I.1 j : ℝ))
    rw [hAttach,hT]
    simpa only [Rat.cast_sum] using
      (show (((∑ n ∈ T, r.sameSignLaurentCap F I.2.val (I.2.val-n) I.1 j : ℚ) : ℝ)) ≤
          ((∑ q ∈ liftFrequencyBox, r.sameSignLaurentCap F I.2.val q I.1 j : ℚ) : ℝ) from
        by exact_mod_cast r.sum_sameSignLaurentCap_over_targets_le F T I.2.val I.1 j)
  have hRow := Finset.sum_le_sum (s := Finset.univ) fun j _ => hRows j
  have hFree := r.signedFreeEntry_ge I.2.val I.1 he
  rw [Fintype.sum_prod_type]
  simp only [exteriorWeight,exteriorRho,exteriorSign,exteriorMatrix,ite_true,Complex.add_re,
    Complex.ofReal_re,GaussianRat.toComplex_eq,sub_self]
  push_cast
  nlinarith only [hRow,hFree]

theorem exterior_signed_coercivity (r : MiddleWindowRow) (e : ℝ)
    (F T : Finset TransverseIndex) (hDisj : Disjoint F T) (he : e ∈ r.energies)
    (x : LiftRow × T → ℂ) :
    (∑ I, (r.exteriorWeight F I.2.val I.1 : ℝ)*‖x I‖^2) ≤
      finiteSignedQuadratic (r.exteriorMatrix e T) (r.exteriorSign T) x := by
  apply le_trans
  · exact Finset.sum_le_sum fun I _ =>
      mul_le_mul_of_nonneg_right (r.exteriorWeight_le_rowGap e F T hDisj he I) (sq_nonneg _)
  · refine finiteSignedQuadratic_ge_of_rows _ (r.exteriorMatrix_isHermitian e T) (r.exteriorSign T)
      ?_ (exteriorPairCap T) (exteriorPairCap_nonneg T) (exteriorPairCap_symm T) ?_ x
    · intro I
      rcases r.liftRowSignature_eq_one_or_neg_one I.2.val I.1 with h|h <;>
        simp [exteriorSign,h]
    · intro I J hIJ _
      simpa only [exteriorMatrix,hIJ,ite_false,add_zero,exteriorPairCap] using
        gaussianCoefficient_norm_le_absBound (rotatedLiftPotential (I.2.val-J.2.val) I.1 J.1)

end MiddleWindowRow
end PeriodicAcoustic.Class65
