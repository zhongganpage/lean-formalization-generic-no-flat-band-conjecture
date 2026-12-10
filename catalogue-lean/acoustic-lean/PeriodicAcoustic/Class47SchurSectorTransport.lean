import PeriodicAcoustic.Class43CrossingRank
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Group.Commute.Units

/-! Exact transport of reducing sectors through a Schur complement. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class47

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- An invertible diagonal block commutes with the inverse sector
action whenever the block itself commutes with that action. -/
private theorem commute_ringInverse_of_isUnit (Q D : Y →L[ℂ] Y) (hD : IsUnit D)
    (h : Q.comp D = D.comp Q) :
    Q.comp (Ring.inverse D) = (Ring.inverse D).comp Q := by
  obtain ⟨u,rfl⟩ := hD
  rw [Ring.inverse_unit]
  change Commute Q (↑u⁻¹ : Y →L[ℂ] Y)
  exact Commute.units_inv_right (show Commute Q (u : Y →L[ℂ] Y) from h)

/-- A common reducing sector of the three operator blocks and the
invertible exterior block remains reducing after exact elimination. -/
theorem schurComplement_intertwines
    (QX : X →L[ℂ] X) (QY : Y →L[ℂ] Y)
    (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y →L[ℂ] Y)
    (hD : IsUnit D)
    (hA : QX.comp A = A.comp QX) (hB : QX.comp B = B.comp QY)
    (hC : QY.comp C = C.comp QX) (hDD : QY.comp D = D.comp QY) :
    let F := A-B.comp ((Ring.inverse D).comp C)
    QX.comp F = F.comp QX := by
  dsimp only
  have hG : QX.comp (B.comp ((Ring.inverse D).comp C)) =
      (B.comp ((Ring.inverse D).comp C)).comp QX := by
    calc
      _ = (QX.comp B).comp ((Ring.inverse D).comp C) := by rw [ContinuousLinearMap.comp_assoc]
      _ = B.comp ((QY.comp (Ring.inverse D)).comp C) := by
        rw [hB,ContinuousLinearMap.comp_assoc,ContinuousLinearMap.comp_assoc]
      _ = B.comp ((Ring.inverse D).comp (C.comp QX)) := by
        rw [commute_ringInverse_of_isUnit QY D hD hDD,ContinuousLinearMap.comp_assoc,hC]
      _ = _ := by simp only [ContinuousLinearMap.comp_assoc]
  rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp,hA,hG]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A self-adjoint sector action preserving a closed subspace also
preserves its orthogonal complement and commutes with its orthogonal
projection. -/
theorem starProjection_commutes_of_symmetric_invariant
    (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (Q : H →L[ℂ] H) (hQ : Q.toLinearMap.IsSymmetric)
    (hK : ∀ x ∈ K, Q x ∈ K) :
    K.starProjection.comp Q = Q.comp K.starProjection := by
  have hK' (x : H) (hx : x ∈ Kᗮ) : Q x ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal'] at hx ⊢
    intro y hy
    have h := hQ x y
    change inner ℂ (Q x) y = inner ℂ x (Q y) at h
    exact h.trans (hx _ (hK _ hy))
  ext x : 1
  change K.starProjection (Q x) = Q (K.starProjection x)
  apply K.eq_starProjection_of_mem_orthogonal (hK _ (K.starProjection_apply_mem x))
  rw [← map_sub]
  exact hK' _ (K.sub_starProjection_mem_orthogonal x)

/-- The kernel of the central pencil is invariant under any commuting
sector action, as required for the compressed projection. -/
theorem ker_invariant_of_commuting (T Q : H →L[ℂ] H) (h : T.comp Q = Q.comp T) :
    ∀ x ∈ T.ker, Q x ∈ T.ker := by
  intro x hx
  change T (Q x) = 0
  have he := DFunLike.congr_fun h x
  change T (Q x) = Q (T x) at he
  rw [he,show T x = 0 from hx,map_zero]


/-- Restrict a sector action to an invariant closed subspace. -/
def restrictedSectorAction (M : Submodule ℂ H) (Q : H →L[ℂ] H)
    (hM : ∀ x ∈ M, Q x ∈ M) : M →L[ℂ] M :=
  (Q.comp M.subtypeL).codRestrict M (fun x => hM _ x.property)

/-- Orthogonal compression of a commuting pencil block intertwines the
induced sector actions on its range and domain subspaces. -/
theorem compression_intertwines_of_commuting
    (M N : Submodule ℂ H) [M.HasOrthogonalProjection] (Q P : H →L[ℂ] H)
    (hQ : Q.toLinearMap.IsSymmetric) (hM : ∀ x ∈ M, Q x ∈ M)
    (hN : ∀ x ∈ N, Q x ∈ N) (hP : P.comp Q = Q.comp P) :
    let T := M.orthogonalProjectionOnto.comp (P.comp N.subtypeL)
    (restrictedSectorAction M Q hM).comp T = T.comp (restrictedSectorAction N Q hN) := by
  dsimp only
  ext x : 1
  apply Subtype.ext
  change Q (M.starProjection (P (x : H))) = M.starProjection (P (Q (x : H)))
  have hMQ := DFunLike.congr_fun (starProjection_commutes_of_symmetric_invariant M Q hQ hM) (P (x : H))
  have hPQ := DFunLike.congr_fun hP (x : H)
  change M.starProjection (Q (P (x : H))) = Q (M.starProjection (P (x : H))) at hMQ
  change P (Q (x : H)) = Q (P (x : H)) at hPQ
  rw [← hMQ,hPQ]


/-- A self-adjoint operator that preserves a subspace also preserves
the orthogonal complement. -/
theorem orthogonal_invariant_of_symmetric
    (K : Submodule ℂ H) (Q : H →L[ℂ] H) (hQ : Q.toLinearMap.IsSymmetric)
    (hK : ∀ x ∈ K, Q x ∈ K) : ∀ x ∈ Kᗮ, Q x ∈ Kᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal'] at hx ⊢
  intro y hy
  have h := hQ x y
  change inner ℂ (Q x) y = inner ℂ x (Q y) at h
  exact h.trans (hx _ (hK _ hy))

/-- The sector action on an invariant subspace inherits symmetry. -/
theorem restrictedSectorAction_isSymmetric (M : Submodule ℂ H) (Q : H →L[ℂ] H)
    (hM : ∀ x ∈ M, Q x ∈ M) (hQ : Q.toLinearMap.IsSymmetric) :
    (restrictedSectorAction M Q hM).toLinearMap.IsSymmetric := by
  intro x y
  exact hQ (x : H) (y : H)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If the distinguished basis vector belongs to the first sector and
the other vectors to its orthogonal sector, an intertwining Schur
operator has a zero off-diagonal distinguished column. -/
theorem matrix_distinguishedColumn_eq_zero_of_intertwining
    (b : OrthonormalBasis (Option ι) ℂ H) (F Q : H →L[ℂ] H)
    (hQ : Q.toLinearMap.IsSymmetric) (hF : Q.comp F = F.comp Q)
    (h₀ : Q (b none) = b none) (hRest : ∀ i : ι, Q (b (some i)) = 0) (i : ι) :
    LinearMap.toMatrix b.toBasis b.toBasis F.toLinearMap (some i) none = 0 := by
  have hFix : Q (F (b none)) = F (b none) := by
    have h := DFunLike.congr_fun hF (b none)
    change Q (F (b none)) = F (Q (b none)) at h
    rwa [h₀] at h
  have he := hQ (b (some i)) (F (b none))
  change inner ℂ (Q (b (some i))) (F (b none)) = inner ℂ (b (some i)) (Q (F (b none))) at he
  rw [hRest i,inner_zero_left,hFix] at he
  rw [LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.repr_apply_apply,b.coe_toBasis]
  exact he.symm


/-- At a reducing crossing, the derivative of an actual Schur matrix
entry is just the same entry of the central compression derivative. -/
theorem hasDerivAt_schurMatrixEntry [CompleteSpace Y]
    (b : OrthonormalBasis (Option ι) ℂ H)
    (A : ℝ → H →L[ℂ] H) (B : ℝ → Y →L[ℂ] H)
    (C : ℝ → H →L[ℂ] Y) (D : ℝ → Y →L[ℂ] Y) (A' : H →L[ℂ] H)
    (hA : HasDerivAt A A' 0) (hB : DifferentiableAt ℝ B 0)
    (hC : DifferentiableAt ℝ C 0) (hD : AnalyticAt ℝ D 0)
    (hB₀ : B 0 = 0) (hC₀ : C 0 = 0) (hunit : IsUnit (D 0)) (i j : Option ι) :
    let F (s : ℝ) := A s-(B s).comp ((Ring.inverse (D s)).comp (C s))
    HasDerivAt (fun s => LinearMap.toMatrix b.toBasis b.toBasis (F s).toLinearMap i j)
      (LinearMap.toMatrix b.toBasis b.toBasis A'.toLinearMap i j) 0 := by
  let : FiniteDimensional ℂ H := Module.Finite.of_basis b.toBasis
  let entry := ((b.toBasis.coord i).toContinuousLinearMap).comp
    (ContinuousLinearMap.apply ℂ H (b j))
  have hf := Class43.hasDerivAt_crossingSchur A B C D A' hA hB hC hD hB₀ hC₀ hunit
  have he (P : H →L[ℂ] H) : entry P = LinearMap.toMatrix b.toBasis b.toBasis P.toLinearMap i j := by
    simp [entry,LinearMap.toMatrix_apply,Module.Basis.coord_apply]
  have h := (entry.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hf
  change HasDerivAt (fun s => entry (A s-(B s).comp ((Ring.inverse (D s)).comp (C s))))
    (entry A') 0 at h
  simpa only [he] using h

end PeriodicAcoustic.Class47
