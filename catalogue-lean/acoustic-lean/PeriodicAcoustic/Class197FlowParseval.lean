import PeriodicAcoustic.Class197FlowHilbertSum

/-! Coordinates and Parseval identities for the actual projected vectors. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class197

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T θ : ℝ} (U : BlochReturnFlow H T θ) (hT : 0 < T)

theorem flowProjection_of_otherMode {i j : ℤ} (hij : i ≠ j)
    (u : flowModeRange U hT j) : flowProjection U i (u : H) = 0 := by
  obtain ⟨v,hv⟩ := u.property
  let x := flowProjection U i (u : H)
  have hSelf := inner_eigen_flowProjection U hT i x (u : H)
    (flowProjection_eigen U hT i (u : H))
  have hOrth := flowProjections_distinct_orthogonal U hT hij (u : H) v
  change flowProjection U j v = (u : H) at hv
  rw [hv] at hOrth
  exact inner_self_eq_zero.mp (hSelf.trans hOrth)

def flowModeCoordinates : H ≃ₗᵢ[ℂ] lp (fun j => flowModeRange U hT j) 2 :=
  (flowModeRange_isHilbertSum U hT).linearIsometryEquiv

theorem flowModeCoordinates_hasSum (u : H) :
    HasSum (fun j => (flowModeCoordinates U hT u j : H)) u := by
  let h := flowModeRange_isHilbertSum U hT
  have hh := h.hasSum_linearIsometryEquiv_symm (h.linearIsometryEquiv u)
  rw [LinearIsometryEquiv.symm_apply_apply] at hh
  exact hh

theorem flowModeCoordinates_apply (u : H) (i : ℤ) :
    (flowModeCoordinates U hT u i : H) = flowProjection U i u := by
  let v := flowModeCoordinates U hT u
  have hSum := (flowModeProjection U hT i).hasSum (flowModeCoordinates_hasSum U hT u)
  have he (j : ℤ) : flowModeProjection U hT i (v j : H) =
      if j = i then (v i : H) else 0 := by
    by_cases hj : j = i
    · subst j
      obtain ⟨w,hw⟩ := (v i).property
      change flowProjection U i w = (v i : H) at hw
      rw [flowModeProjection_apply,←hw,flowProjection_idempotent U hT i]
      simp
    · simp only [flowModeProjection_apply,hj,ite_false]
      exact flowProjection_of_otherMode U hT (Ne.symm hj) (v j)
  change HasSum (fun j => flowModeProjection U hT i (v j : H)) (flowModeProjection U hT i u) at hSum
  simp_rw [he] at hSum
  exact (hasSum_ite_eq i (v i : H)).unique hSum

include hT in
theorem hasSum_flowProjections (u : H) : HasSum (fun j => flowProjection U j u) u := by
  simpa only [flowModeCoordinates_apply U hT] using flowModeCoordinates_hasSum U hT u

include hT in
theorem hasSum_inner_flowProjections (u v : H) :
    HasSum (fun j => inner ℂ (flowProjection U j u) (flowProjection U j v)) (inner ℂ u v) := by
  let Q := flowModeCoordinates U hT
  have hh := lp.hasSum_inner (𝕜 := ℂ) (Q u) (Q v)
  rw [Q.inner_map_map] at hh
  change HasSum (fun j => inner ℂ ((Q u j : H)) ((Q v j : H))) (inner ℂ u v) at hh
  simpa only [Q,flowModeCoordinates_apply U hT] using hh

end PeriodicAcoustic.Class197
