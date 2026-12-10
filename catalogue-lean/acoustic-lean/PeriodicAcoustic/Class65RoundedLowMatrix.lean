import PeriodicAcoustic.Class65RoundedPhysicalEdges

/-! Exact symmetric rounded low-strip comparison, including duplicated
placements from distinct low crossing terms. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

abbrev LowPlacement := (DetuningRow × DetuningRow) × ℝ

def lowVerticalLayers (p : DetuningRegime) : Finset ℤ :=
  Finset.Icc (1-(p.strip : ℤ)) p.strip

theorem mem_lowVerticalLayers (p : DetuningRegime) (r : ℤ) :
    r ∈ p.lowVerticalLayers ↔ r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip := by
  simp only [lowVerticalLayers, Finset.mem_Icc]
  omega

def lowEdges (p : DetuningRegime) : Finset DetuningRow :=
  ({0,1} : Finset ℤ).product p.lowVerticalLayers

def baseLowPlacement (p : DetuningRegime) (i : DetuningRow) (a b : ForceOffset) : LowPlacement :=
  let j := (i.1-2,i.2-1)
  ((forceInput j b,forceInput i a),
    (p.lowPlacement i.2 (p.forceInputGrid j b) (p.forceInputGrid i a) : ℝ)/100000000)

def baseLowPlacements (p : DetuningRegime) : List LowPlacement :=
  p.lowEdges.toList.flatMap fun i =>
    (Finset.univ : Finset ForceOffset).toList.flatMap fun a =>
      (Finset.univ : Finset ForceOffset).toList.map fun b => p.baseLowPlacement i a b

def flippedLowPlacement (t : LowPlacement) : LowPlacement := ((t.1.2,t.1.1),t.2)

def roundedLowPlacements (p : DetuningRegime) : List LowPlacement :=
  p.baseLowPlacements ++ p.baseLowPlacements.map flippedLowPlacement

def roundedLowWeight (p : DetuningRegime) (i j : DetuningRow) : ℝ :=
  (p.roundedLowPlacements.map (fun t => if t.1 = (i,j) then t.2 else 0)).sum

theorem roundedLowWeight_symmetric (p : DetuningRegime) (i j : DetuningRow) :
    p.roundedLowWeight i j = p.roundedLowWeight j i := by
  unfold roundedLowWeight roundedLowPlacements
  simp only [List.map_append, List.sum_append, List.map_map]
  have h (t : LowPlacement) : (if (flippedLowPlacement t).1 = (i,j) then (flippedLowPlacement t).2 else 0) =
      if t.1 = (j,i) then t.2 else 0 := by
    rcases t with ⟨⟨a,b⟩,w⟩
    simp only [flippedLowPlacement, Prod.mk.injEq, and_comm]
  have h' (t : LowPlacement) : (if (flippedLowPlacement t).1 = (j,i) then (flippedLowPlacement t).2 else 0) =
      if t.1 = (i,j) then t.2 else 0 := by
    rcases t with ⟨⟨a,b⟩,w⟩
    simp only [flippedLowPlacement, Prod.mk.injEq, and_comm]
  have hMap :
      (p.baseLowPlacements.map ((fun t => if t.1 = (i,j) then t.2 else 0) ∘ flippedLowPlacement)).sum =
        (p.baseLowPlacements.map (fun t => if t.1 = (j,i) then t.2 else 0)).sum := by
    congr 1
    apply List.map_congr_left
    exact fun t _ => h t
  have hMap' :
      (p.baseLowPlacements.map ((fun t => if t.1 = (j,i) then t.2 else 0) ∘ flippedLowPlacement)).sum =
        (p.baseLowPlacements.map (fun t => if t.1 = (i,j) then t.2 else 0)).sum := by
    congr 1
    apply List.map_congr_left
    exact fun t _ => h' t
  rw [hMap,hMap']
  exact add_comm _ _

theorem roundedLowWeight_nonneg (p : DetuningRegime) (i j : DetuningRow) :
    0 ≤ p.roundedLowWeight i j := by
  apply List.sum_nonneg
  intro w hw
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
  have ht' : 0 ≤ t.2 := by
    rcases List.mem_append.mp ht with ht₁ | ht₂
    · obtain ⟨e,_,ht₁⟩ := List.mem_flatMap.mp ht₁
      obtain ⟨a,_,ht₁⟩ := List.mem_flatMap.mp ht₁
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht₁
      unfold baseLowPlacement
      positivity
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht₂
      obtain ⟨e,_,hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨a,_,hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
      unfold flippedLowPlacement baseLowPlacement
      positivity
  split <;> positivity

theorem roundedLowWeight_finite_pairs (p : DetuningRegime) :
    Function.HasFiniteSupport (fun i : DetuningRow × DetuningRow => p.roundedLowWeight i.1 i.2) := by
  let S := (p.roundedLowPlacements.map Prod.fst).toFinset
  apply S.finite_toSet.subset
  intro i hi
  change p.roundedLowWeight i.1 i.2 ≠ 0 at hi
  by_contra hn
  apply hi
  unfold roundedLowWeight
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  have he : t.1 ≠ (i.1,i.2) := by
    intro he
    apply hn
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,he⟩)
  rw [ite_eq_right he]

private theorem sum_lowPlacements_weighted (L : List LowPlacement) (z : DetuningRow → ℝ) :
    (∑' k : DetuningRow × DetuningRow, ((L.map (fun t => if t.1 = k then t.2 else 0)).sum)*
      z k.1*z k.2) = (L.map (fun t => t.2*z t.1.1*z t.1.2)).sum := by
  classical
  have hFin (L : List LowPlacement) : Function.HasFiniteSupport (fun k : DetuningRow × DetuningRow =>
      ((L.map (fun t => if t.1 = k then t.2 else 0)).sum)*z k.1*z k.2) := by
    let S := (L.map Prod.fst).toFinset
    apply S.finite_toSet.subset
    intro k hk
    by_contra hn
    apply hk
    simp only [Function.mem_support] at hk ⊢
    have he : (L.map (fun t => if t.1 = k then t.2 else 0)).sum = 0 := by
      have he' : (L.map (fun t => if t.1 = k then t.2 else 0)) = L.map (fun _ => (0 : ℝ)) := by
        apply List.map_congr_left
        intro t ht
        have hne : t.1 ≠ k := by
          intro h
          apply hn
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,h⟩)
        rw [ite_eq_right hne]
      simp [he']
    simp [he]
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    have h0 : Summable (fun k : DetuningRow × DetuningRow =>
        (if t.1 = k then t.2 else 0)*z k.1*z k.2) := by
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
        summable_of_hasFiniteSupport (hFin [t])
    rw [h0.tsum_add (summable_of_hasFiniteSupport (hFin L))]
    congr 1
    · rw [tsum_eq_single t.1]
      · simp
      · intro k hk
        simp [Ne.symm hk]

theorem lowWeight_pairing_eq_placements (p : DetuningRegime) (z : DetuningRow → ℝ) :
    (∑' k : DetuningRow × DetuningRow, p.roundedLowWeight k.1 k.2*z k.1*z k.2) =
      2*(p.baseLowPlacements.map (fun t => t.2*z t.1.1*z t.1.2)).sum := by
  unfold roundedLowWeight
  simp_rw [show ∀ k : DetuningRow × DetuningRow, (k.1,k.2) = k from fun _ => rfl]
  rw [sum_lowPlacements_weighted]
  unfold roundedLowPlacements
  simp only [List.map_append, List.sum_append, List.map_map]
  have h : (fun t : LowPlacement => (flippedLowPlacement t).2*z (flippedLowPlacement t).1.1*
      z (flippedLowPlacement t).1.2) = (fun t : LowPlacement => t.2*z t.1.1*z t.1.2) := by
    funext t
    unfold flippedLowPlacement
    ring
  simp only [Function.comp_def,h,two_mul]

end PeriodicAcoustic.Class65.DetuningRegime
