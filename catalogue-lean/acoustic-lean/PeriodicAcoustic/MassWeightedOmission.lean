import PeriodicAcoustic.MassWeightedComplexSchurResidual

/-! Omission in the physical complex fibre implies injectivity of its
mass-normalized and exterior-weighted block. -/

noncomputable section

open UnitAddTorus ContinuousLinearMap
open scoped InnerProductSpace

namespace PeriodicAcoustic.ComplexResidual

attribute [local instance] circleHaarMeasureSpace

section ReverseCongruence

variable {P X Y : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

private theorem chartAdjoint_injective (L : P ≃L[ℂ] X) : Function.Injective L.toContinuousLinearMap.adjoint := by
  change Function.Injective L.toContinuousLinearMap.adjoint.toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  change L.toContinuousLinearMap.adjoint v = 0 at hv
  obtain ⟨x, hx⟩ := L.surjective v
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  calc
    inner ℂ v v = inner ℂ (L x) v := congrArg (fun t => inner ℂ t v) hx.symm
    _ = inner ℂ x (L.toContinuousLinearMap.adjoint v) :=
      (adjoint_inner_right (𝕜 := ℂ) (E := P) (F := X) L.toContinuousLinearMap x v).symm
    _ = 0 := by rw [hv, inner_zero_right]

private theorem reverse_mass_pair
    (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (T : Y →L[ℂ] Y)
    (L : P ≃L[ℂ] X) (J : Y ≃L[ℂ] Y) (x : P) (y : Y)
    (h : let Lmap := L.toContinuousLinearMap
         let Jmap := J.toContinuousLinearMap
         ((Lmap.adjoint.comp (A.comp Lmap)) x + (Lmap.adjoint.comp (B.comp Jmap)) y,
           (Jmap.adjoint.comp (C.comp Lmap)) x + (Jmap.adjoint.comp (T.comp Jmap)) y) = 0) :
    (A (L x) + B (J y), C (L x) + T (J y)) = 0 := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, Prod.fst_zero] at hx
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, Prod.snd_zero] at hy
  rw [← map_add] at hx hy
  exact Prod.ext (chartAdjoint_injective L (hx.trans (map_zero _).symm))
    (chartAdjoint_injective J (hy.trans (map_zero _).symm))

end ReverseCongruence

private abbrev exteriorNormedSpace (S : Finset Index) : NormedSpace ℂ (exteriorGraph 0 S) :=
  (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace

set_option maxHeartbeats 1800000 in
/-- An omitting complex phase makes the normalized mass/weighted Schur
block injective. Here `D` is the normalized exterior compression. -/
theorem massWeightedBlock_injective_of_not_complexPresent (A : Field) (hA : BoundedField A)
    (E : ℝ) (z : Fin 3 → ℂ) (S : Finset Index) (W : ComparableFourierWeight)
    (D : exteriorGraph 0 S ≃L[ℂ] exteriorGraph 0 S)
    (hD : D.toContinuousLinearMap = weightedExteriorCompression W A hA E z S)
    (hO : ¬ ComplexPresent A hA E z) :
    Function.Injective (@Schur.continuousBlock _ _ _ _ _ (exteriorNormedSpace S)
      (massWeightedLowBlock A hA E z S) (massWeightedUpperBlock A hA E z S W)
      (massWeightedLowerBlock A hA E z S W) D) := by
  let G := formGraphSplit 0 S
  let L := lowMassChart S
  let J := W.exteriorChart S
  let P := complexFormPencil A hA E z
  let Al := lowBlock A hA E z S
  let Bl := upperBlock A hA E z S
  let Cl := lowerBlock A hA E z S
  let Tl := complexExteriorCompression A hA E z S
  let Am := massWeightedLowBlock A hA E z S
  let U := massWeightedUpperBlock A hA E z S W
  let V := massWeightedLowerBlock A hA E z S W
  let M := @Schur.continuousBlock _ _ _ _ _ (exteriorNormedSpace S) Am U V D
  have hsplit (v : lowGraph 0 S × exteriorGraph 0 S) :
      G.symm (P (G v)) = (Al v.1 + Bl v.2, Cl v.1 + Tl v.2) := by
    apply Prod.ext <;>
      simp only [G, P, Al, Bl, Cl, Tl, lowBlock, upperBlock, lowerBlock, complexExteriorCompression,
        formGraphSplit_symm_fst, formGraphSplit_symm_snd, formGraphSplit_apply, comp_apply,
        Submodule.subtypeL_apply, map_add, Prod.fst_add, Prod.snd_add]
  change Function.Injective M.toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  change (Am v.1 + U v.2, V v.1 + D v.2) = 0 at hv
  have hdv : D v.2 = weightedExteriorCompression W A hA E z S v.2 := DFunLike.congr_fun hD _
  have hnorm : (Am v.1 + U v.2, V v.1 + weightedExteriorCompression W A hA E z S v.2) = 0 :=
    (congrArg (fun t => (Am v.1 + U v.2, V v.1 + t)) hdv).symm.trans hv
  have hraw := @reverse_mass_pair (EuclideanSpace ℂ S) (lowGraph 0 S) (exteriorGraph 0 S)
    _ _ _ _ (Submodule.innerProductSpace (lowGraph 0 S)) _ _
    (Submodule.innerProductSpace (exteriorGraph 0 S)) _ Al Bl Cl Tl L J v.1 v.2 hnorm
  let w := G (L v.1, J v.2)
  have hp : P w = 0 := G.symm.map_eq_zero_iff.mp ((hsplit (L v.1, J v.2)).trans hraw)
  have hw : w = 0 := by
    by_contra hn
    exact hO ⟨w, hn, hp⟩
  have hz : (L v.1, J v.2) = 0 := G.map_eq_zero_iff.mp hw
  exact Prod.ext (L.map_eq_zero_iff.mp (congrArg Prod.fst hz)) (J.map_eq_zero_iff.mp (congrArg Prod.snd hz))

end PeriodicAcoustic.ComplexResidual
