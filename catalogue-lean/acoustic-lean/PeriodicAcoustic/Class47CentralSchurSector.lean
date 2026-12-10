import PeriodicAcoustic.Class47LocalPhysicalSchur
import PeriodicAcoustic.Class47StationaryPivot

/-! The actual central Schur compression preserves an axial sector
whenever the physical pencil does along its transverse slice. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class47

open Class43

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A symmetric action that commutes with the central and current
pencil preserves the exact central Schur compression. -/
theorem centralSchurCompression_intertwines
    (P : ℝ × ℝ → H →L[ℂ] H) (Q : H →L[ℂ] H) (hQ : Q.toLinearMap.IsSymmetric)
    (hCenter : (P (0,0)).comp Q = Q.comp (P (0,0)))
    (z : ℝ × ℝ) (hz : (P z).comp Q = Q.comp (P z)) :
    let Q₀ := restrictedSectorAction (P (0,0)).ker Q (ker_invariant_of_commuting _ _ hCenter)
    Q₀.comp (centralSchurCompression P z) = (centralSchurCompression P z).comp Q₀ := by
  let K := (P (0,0)).ker
  let : CompleteSpace K := (P (0,0)).isClosed_ker.completeSpace_coe
  let : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  let L := K.orthogonalProjectionOnto
  let R := Kᗮ.orthogonalProjectionOnto
  let U := L.comp ((P z).comp K.subtypeL)
  let B := L.comp ((P z).comp Kᗮ.subtypeL)
  let C := R.comp ((P z).comp K.subtypeL)
  let D := R.comp ((P z).comp Kᗮ.subtypeL)
  let hK := ker_invariant_of_commuting _ _ hCenter
  let hR := orthogonal_invariant_of_symmetric K Q hQ hK
  let Q₀ := restrictedSectorAction K Q hK
  let Q₁ := restrictedSectorAction Kᗮ Q hR
  have hU : Q₀.comp U = U.comp Q₀ := compression_intertwines_of_commuting K K Q (P z) hQ hK hK hz
  have hB : Q₀.comp B = B.comp Q₁ := compression_intertwines_of_commuting K Kᗮ Q (P z) hQ hK hR hz
  have hC : Q₁.comp C = C.comp Q₀ := compression_intertwines_of_commuting Kᗮ K Q (P z) hQ hR hK hz
  have hD : Q₁.comp D = D.comp Q₁ := compression_intertwines_of_commuting Kᗮ Kᗮ Q (P z) hQ hR hR hz
  change Q₀.comp (U-B.comp ((Ring.inverse D).comp C)) =
    (U-B.comp ((Ring.inverse D).comp C)).comp Q₀
  by_cases hUnit : IsUnit D
  · exact schurComplement_intertwines Q₀ Q₁ U B C D hUnit hU hB hC hD
  · simpa only [Ring.inverse_non_unit _ hUnit,ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero,sub_zero] using hU

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The true compression of the stationary pencil has its distinguished
column identically separated on the transverse slice, in a central
basis with one axial-zero direction and all others of zero axial mean. -/
theorem stationary_centralSchur_transverseSlice_column_zero
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c b e : Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (hA : BoundedField (stationaryField α G c)) (E : ℝ)
    (basis : OrthonormalBasis (Option ι) ℂ
      (formPencil (stationaryField α G c) hA E (linkedPhase (b+(0:ℝ) • e) c 0)).ker)
    (h₀ : passiveMeanGraph {0} 0 (basis none : formGraph 0) = (basis none : formGraph 0))
    (hRest : ∀ i : ι, passiveMeanGraph {0} 0 (basis (some i) : formGraph 0) = 0)
    (η : ℝ) (i : ι) :
    let P (z : ℝ × ℝ) := formPencil (stationaryField α G c) hA E (linkedPhase (b+z.2 • e) c z.1)
    LinearMap.toMatrix basis.toBasis basis.toBasis (centralSchurCompression P (0,η)).toLinearMap
      (some i) none = 0 := by
  dsimp only
  let P (z : ℝ × ℝ) := formPencil (stationaryField α G c) hA E (linkedPhase (b+z.2 • e) c z.1)
  let Q := passiveMeanGraph {0} 0
  have hQ : Q.toLinearMap.IsSymmetric := fun u v => passiveMeanGraph_inner {0} 0 u v
  have hCenter : (P (0,0)).comp Q = Q.comp (P (0,0)) :=
    stationaryLinkedPencil_transverseSlice_commutes α G c b e hG hA E 0
  have hz : (P (0,η)).comp Q = Q.comp (P (0,η)) :=
    stationaryLinkedPencil_transverseSlice_commutes α G c b e hG hA E η
  let hK := ker_invariant_of_commuting _ _ hCenter
  let Q₀ := restrictedSectorAction (P (0,0)).ker Q hK
  change LinearMap.toMatrix basis.toBasis basis.toBasis
    (centralSchurCompression P (0,η)).toLinearMap (some i) none = 0
  apply matrix_distinguishedColumn_eq_zero_of_intertwining basis _ Q₀
    (restrictedSectorAction_isSymmetric _ _ hK hQ)
    (centralSchurCompression_intertwines P Q hQ hCenter (0,η) hz)
  · apply Subtype.ext
    change Q (basis none : formGraph 0) = (basis none : formGraph 0)
    exact h₀
  · intro j
    apply Subtype.ext
    change Q (basis (some j) : formGraph 0) = 0
    exact hRest j

end PeriodicAcoustic.Class47
