import PeriodicAcoustic.Class59AxialForceBound

/-! The literal normalized kernel equation gives the negative axial force
as its free kinetic residual on the retained Hilbert block. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class59

private theorem extendedLabel_injective :
    Function.Injective (fun a : Fin 6 × Bool => reflectedRow a.1 a.2) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ he
  cases s <;> cases t <;> simp [reflectedRow] at he ⊢ <;> omega

private theorem mem_extendedLabel (n : ℤ) (hlo : -6 ≤ n) (hhi : n ≤ 5) :
    ∃ a : Fin 6 × Bool, reflectedRow a.1 a.2 = n := by
  by_cases h : 0 ≤ n
  · let i : Fin 6 := ⟨n.toNat, by omega⟩
    refine ⟨(i,false), ?_⟩
    simp [reflectedRow, i, Int.toNat_of_nonneg h]
  · let i : Fin 6 := ⟨(-1-n).toNat, by omega⟩
    refine ⟨(i,true), ?_⟩
    simp [reflectedRow, i]
    omega

private theorem retainedLabel_bounds (i : Fin 4 × Bool) :
    -4 ≤ reflectedRow i.1 i.2 ∧ reflectedRow i.1 i.2 ≤ 3 := by
  rcases i with ⟨i,s⟩
  have hi := i.isLt
  cases s <;> simp [reflectedRow] <;> omega

theorem retainedAxialForce_apply_eq_normalized (f : CellL2) (m : TransverseMode)
    (i : Fin 4 × Bool) :
    retainedAxialForce f m i =
      ∑ r ∈ Class49.tensor.outgoing (Fin.cons (reflectedRow i.1 i.2) m),
        normalizedAxialEntry (Fin.cons (reflectedRow i.1 i.2) m) r * mFourierCoeff f r := by
  let n := reflectedRow i.1 i.2
  let G (j : Fin 6 × Bool) (a : AxialHop) : ℂ :=
    let r := reflectedRow j.1 j.2
    if axialHopLabel a 0 = n-r then
      normalizedAxialMomentum n * Class49.tensor.coefficient (axialHopLabel a) 0 0 *
        normalizedAxialMomentum r * mFourierCoeff f (Fin.cons r (m-Fin.tail (axialHopLabel a)))
    else 0
  unfold retainedAxialForce
  rw [assembleAxialBlock_apply, outgoing_eq_map_axialHopInput, Finset.sum_map]
  simp only [lp.coeFn_sum, Finset.sum_apply, axialInputForce_apply]
  change (∑ j : Fin 6, ∑ t : Bool, ∑ a : AxialHop, G (j,t) a) =
    ∑ a : AxialHop, normalizedAxialEntry (Fin.cons n m) (axialHopInput (Fin.cons n m) a) *
      mFourierCoeff f (axialHopInput (Fin.cons n m) a)
  rw [← Fintype.sum_prod_type (fun j : Fin 6 × Bool => ∑ a : AxialHop, G j a), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hq := axialHopLabel_axial_le a
  have hn := retainedLabel_bounds i
  change -4 ≤ n ∧ n ≤ 3 at hn
  obtain ⟨j, hj⟩ := mem_extendedLabel (n-axialHopLabel a 0) (by omega) (by omega)
  rw [Finset.sum_eq_single j]
  · have hCond : axialHopLabel a 0 = n - reflectedRow j.1 j.2 := by omega
    have hInput : axialHopInput (Fin.cons n m) a =
        Fin.cons (reflectedRow j.1 j.2) (m-Fin.tail (axialHopLabel a)) := by
      change (Fin.cons n m - axialHopLabel a) =
        Fin.cons (reflectedRow j.1 j.2) (m-Fin.tail (axialHopLabel a))
      funext k
      refine Fin.cases ?_ (fun k => ?_) k
      · exact hj.symm
      · rfl
    have hShift : Fin.cons n m - axialHopInput (Fin.cons n m) a = axialHopLabel a := by
      change Fin.cons n m - (Fin.cons n m - axialHopLabel a) = _
      abel
    rw [normalizedAxialEntry, hShift, hInput]
    simp only [G, hCond, ite_true, Fin.cons_zero]
  · intro k _ hk
    have hne : axialHopLabel a 0 ≠ n - reflectedRow k.1 k.2 := by
      intro he
      apply hk
      apply extendedLabel_injective
      change reflectedRow k.1 k.2 = reflectedRow j.1 j.2
      omega
    simp [G, hne]
  · intro hj'
    exact (hj' (Finset.mem_univ j)).elim

private theorem residualCoefficient_eq_force (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (hu : normalizedPencil e β u = 0) (m : TransverseMode) :
    ((freeTransverseEnergy β m - e : ℝ) : ℂ) • retainedPhysicalFourier (formGraphValue 0 u) m =
      -retainedAxialForce (formGraphValue 0 u) m := by
  ext i
  have h := normalizedAxialRow_of_kernel e β u hu (Fin.cons (reflectedRow i.1 i.2) m)
  rw [← retainedAxialForce_apply_eq_normalized (formGraphValue 0 u) m i, Fin.tail_cons] at h
  simpa only [PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, retainedPhysicalFourier,
    physicalAxialBlockFourier_apply] using eq_neg_of_add_eq_zero_right h

/-- The physical retained block of a normalized kernel lies in the full
free transverse operator domain. -/
theorem retainedPhysicalFourier_freeDomain_of_kernel (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (hu : normalizedPencil e β u = 0) :
    transverseBlockFreeDomain β (retainedPhysicalFourier (formGraphValue 0 u)) := by
  let v := retainedPhysicalFourier (formGraphValue 0 u)
  let R := retainedAxialForce (formGraphValue 0 u)
  have h := transverseBlock_summable_sq ((e : ℂ) • v - R)
  apply h.congr
  intro m
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply]
  have hm := residualCoefficient_eq_force e β u hu m
  change ((freeTransverseEnergy β m-e : ℝ) : ℂ) • v m = -R m at hm
  rw [Complex.ofReal_sub, sub_smul] at hm
  have he : (e : ℂ) • v m - R m = (freeTransverseEnergy β m : ℂ) • v m := by
    rw [sub_eq_add_neg, ← hm]
    abel
  rw [he]

theorem retainedPhysicalFourier_freeResidual_eq_force (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (hu : normalizedPencil e β u = 0) :
    transverseBlockFreeApply β (retainedPhysicalFourier (formGraphValue 0 u))
        (retainedPhysicalFourier_freeDomain_of_kernel e β u hu) -
      (e : ℂ) • retainedPhysicalFourier (formGraphValue 0 u) =
      -retainedAxialForce (formGraphValue 0 u) := by
  apply lp.ext
  funext m
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_neg,
    Pi.neg_apply, transverseBlockFreeApply_coeff, ← sub_smul, ← Complex.ofReal_sub]
  exact residualCoefficient_eq_force e β u hu m

/-- The kinetic residual of each physical retained pair in an actual
normalized kernel has exactly the published B majorant. -/
theorem retainedPhysicalFourier_freeResidual_pair_norm_le (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (hu : normalizedPencil e β u = 0) (i : Fin 4) :
    ‖transversePair i (transverseBlockFreeApply β (retainedPhysicalFourier (formGraphValue 0 u))
        (retainedPhysicalFourier_freeDomain_of_kernel e β u hu) -
      (e : ℂ) • retainedPhysicalFourier (formGraphValue 0 u))‖ ≤
        pairRowBound (axialPairNorm (formGraphValue 0 u)) i := by
  rw [retainedPhysicalFourier_freeResidual_eq_force e β u hu, map_neg, norm_neg]
  exact retainedAxialForce_pair_norm_le (formGraphValue 0 u) i

end PeriodicAcoustic.Class59
