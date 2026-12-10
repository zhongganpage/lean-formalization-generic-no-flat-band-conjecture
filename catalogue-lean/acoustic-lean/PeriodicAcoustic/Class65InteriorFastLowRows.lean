import PeriodicAcoustic.Class65InteriorLowRows

/-! Scan only incident crossing layers, instead of rechecking the whole
low-strip crossing list on every row of the literal certificate. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

private def incidentLayer (i : DetuningRow) (a : ForceOffset) (d : ℤ) : ℤ :=
  i.2+d+((a.2.val : ℤ)-1)

private def lowRowLayerContribution (p : DetuningRegime) (i : DetuningRow)
    (a : ForceOffset) (n d : ℤ) (F : ℤ → ℕ) : ℕ :=
  let r := incidentLayer i a d
  if (r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip) ∧ forceInput (n,r-d) a = i then F r else 0

private def lowLeftTerm (p : DetuningRegime) (x : DetuningRow → ℕ)
    (n : ℤ) (a b : ForceOffset) (r : ℤ) : ℕ :=
  p.lowPlacement r (p.forceInputGrid (n-2,r-1) b) (p.forceInputGrid (n,r) a)*x (forceInput (n,r) a)

private def lowRightTerm (p : DetuningRegime) (x : DetuningRow → ℕ)
    (n : ℤ) (a b : ForceOffset) (r : ℤ) : ℕ :=
  p.lowPlacement r (p.forceInputGrid (n-2,r-1) b) (p.forceInputGrid (n,r) a)*x (forceInput (n-2,r-1) b)

def lowRowResponseFast (p : DetuningRegime) (x : DetuningRow → ℕ) (i : DetuningRow) : ℕ :=
  if i.2.natAbs ≤ p.strip+1 then
    ∑ n ∈ ({0,1} : Finset ℤ),
      ((∑ b : ForceOffset, lowRowLayerContribution p i b (n-2) 1
        (fun r => ∑ a : ForceOffset, lowLeftTerm p x n a b r))+
      (∑ a : ForceOffset, lowRowLayerContribution p i a n 0
        (fun r => ∑ b : ForceOffset, lowRightTerm p x n a b r)))
  else 0

private theorem lowRowLayerContribution_eq_sum (p : DetuningRegime) (i : DetuningRow)
    (a : ForceOffset) (n d : ℤ) (F : ℤ → ℕ) :
    lowRowLayerContribution p i a n d F =
      ∑ r ∈ p.lowVerticalLayers, if forceInput (n,r-d) a = i then F r else 0 := by
  let r := incidentLayer i a d
  have hEq (v : ℤ) (hv : forceInput (n,v-d) a = i) : v = r := by
    have h := congrArg Prod.snd hv
    change v-d-((a.2.val : ℤ)-1) = i.2 at h
    unfold r incidentLayer
    omega
  change (if (r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip) ∧ forceInput (n,r-d) a = i then F r else 0) = _
  by_cases hr : r ∈ p.lowVerticalLayers
  · rw [Finset.sum_eq_single_of_mem r hr]
    · simp [(p.mem_lowVerticalLayers r).mp hr]
    · intro v _ hv
      exact ite_eq_right (fun he => hv (hEq v he))
  · have hr' := fun h => hr ((p.mem_lowVerticalLayers r).mpr h)
    rw [ite_eq_right (fun h => hr' h.1)]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    exact ite_eq_right (fun h => hr ((hEq v h) ▸ hv))

set_option maxHeartbeats 600000 in
theorem lowRowResponseFast_eq (p : DetuningRegime) (x : DetuningRow → ℕ) (i : DetuningRow) :
    p.lowRowResponseFast x i = p.lowRowResponseNat x i := by
  unfold lowRowResponseFast
  by_cases hi : i.2.natAbs ≤ p.strip+1
  · rw [ite_eq_left hi,p.lowRowResponseNat_eq_layers x i hi]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Finset.sum_add_distrib,lowRowLayerContribution_eq_sum]
    refine congrArg₂ Nat.add ?_ ?_
    · let f (r : ℤ) (a b : ForceOffset) :=
        if forceInput (n-2,r-1) b = i then lowLeftTerm p x n a b r else 0
      have hf (r : ℤ) (b : ForceOffset) :
          (if forceInput (n-2,r-1) b = i then ∑ a : ForceOffset, lowLeftTerm p x n a b r else 0) =
            ∑ a : ForceOffset, f r a b := by
        by_cases h : forceInput (n-2,r-1) b = i <;> simp [f,h]
      simp_rw [hf]
      change (∑ b : ForceOffset, ∑ r ∈ p.lowVerticalLayers, ∑ a : ForceOffset, f r a b) =
        ∑ r ∈ p.lowVerticalLayers, ∑ a : ForceOffset, ∑ b : ForceOffset, f r a b
      rw [Finset.sum_comm (s := Finset.univ) (t := p.lowVerticalLayers)]
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_comm
    · let f (r : ℤ) (a b : ForceOffset) :=
        if forceInput (n,r) a = i then lowRightTerm p x n a b r else 0
      simp only [sub_zero]
      have hf (r : ℤ) (a : ForceOffset) :
          (if forceInput (n,r) a = i then ∑ b : ForceOffset, lowRightTerm p x n a b r else 0) =
            ∑ b : ForceOffset, f r a b := by
        by_cases h : forceInput (n,r) a = i <;> simp [f,h]
      simp_rw [hf]
      change (∑ a : ForceOffset, ∑ r ∈ p.lowVerticalLayers, ∑ b : ForceOffset, f r a b) =
        ∑ r ∈ p.lowVerticalLayers, ∑ a : ForceOffset, ∑ b : ForceOffset, f r a b
      exact Finset.sum_comm
  · rw [ite_eq_right hi,p.lowRowResponseNat_eq_zero x i hi]

end PeriodicAcoustic.Class65.DetuningRegime
