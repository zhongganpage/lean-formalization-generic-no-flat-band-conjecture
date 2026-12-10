import PeriodicAcoustic.Class63FiniteLiteralLift
import PeriodicAcoustic.Class63TruncatedLiftExterior

/-! The actual finite exterior always has an inverse with the
same detuning bound as the exterior of the whole lattice. -/

noncomputable section

namespace PeriodicAcoustic.Class63

open Class59

abbrev finiteExteriorLabels (i : Fin 7) (S : Finset TransverseIndex) :=
  S \ transverseDisk (windowRow i)

set_option maxRecDepth 1600 in
set_option maxHeartbeats 600000 in
theorem exists_finiteLiftExteriorEquiv (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ)
    (he : e ≤ ((windowRow i).upper : ℝ)) :
    let X := FiniteLiftRows (finiteExteriorLabels i S)
    ∃ D : X ≃L[ℂ] X,
      D.toContinuousLinearMap = finiteLiftOperator (finiteExteriorLabels i S) (windowRow i) e ∧
      ‖D.symm.toContinuousLinearMap‖ ≤ ((windowRow i).exteriorInverseBound : ℝ) := by
  intro X
  obtain ⟨N,hN,hSupport,hRows⟩ := exists_liftTruncatedExteriorInverse i e he S
  let F := finiteExteriorLabels i S
  let E := finiteLiftOperator F (windowRow i) e
  let Q := finiteRowsCompress F N
  have hInsertQ (u : X) : finiteRowsInsert F (Q u) = N (finiteRowsInsert F u) := by
    change finiteRowsInsert F (finiteRowsCompress F N u) = N (finiteRowsInsert F u)
    rw [finiteRowsCompress_apply]
    apply PiLp.ext
    intro j
    apply lp.ext
    funext m
    rw [finiteRowsInsert_restrict]
    by_cases hm : m ∈ F
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      symm
      apply hSupport
      by_cases hS : m ∈ S
      · exact Or.inr (by
          by_contra hD
          exact hm (Finset.mem_sdiff.mpr ⟨hS,hD⟩))
      · exact Or.inl hS
  have hRight : Function.RightInverse Q E := by
    intro u
    apply PiLp.ext
    intro j
    change finiteLiftOperator F (windowRow i) e (Q u) j = u j
    rw [finiteLiftOperator_apply,hInsertQ]
    have hm := Finset.mem_sdiff.mp j.2.property
    have hRow := hRows (finiteRowsInsert F u) j.1 j.2.val hm.1 hm.2
    have hQ (k : LiftRow) : Q u (k,j.2) = N (finiteRowsInsert F u) k j.2.val := by
      have h := congrArg (fun v : LiftTransverseRows => v k j.2.val) (hInsertQ u)
      change finiteRowsInsertValue F (Q u) k j.2.val = _ at h
      rwa [finiteRowsInsertValue_apply,dite_eq_left j.2.property] at h
    rw [hQ]
    change _ = u j
    change _ = (finiteRowsInsertValue F u) j.1 j.2.val at hRow
    rwa [finiteRowsInsertValue_apply,dite_eq_left j.2.property] at hRow
  have hInj : Function.Injective E := LinearMap.injective_iff_surjective.mpr hRight.surjective
  have hLeft : Function.LeftInverse Q E := by
    intro u
    apply hInj
    exact hRight (E u)
  let D : X ≃L[ℂ] X := {
    toLinearEquiv := {
      toLinearMap := E.toLinearMap
      invFun := Q
      left_inv := hLeft
      right_inv := hRight }
    continuous_toFun := E.continuous
    continuous_invFun := Q.continuous }
  refine ⟨D,rfl,?_⟩
  change ‖Q‖ ≤ _
  exact (finiteRowsCompress_norm_le F N).trans hN

end PeriodicAcoustic.Class63
