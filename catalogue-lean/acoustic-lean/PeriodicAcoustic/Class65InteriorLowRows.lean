import PeriodicAcoustic.Class65RoundedLowMatrix
import PeriodicAcoustic.Class62SharpenedSupport

/-! The rounded low-strip row action as a finite natural-number sum. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

private def interiorLowEdges (p : DetuningRegime) : Finset DetuningRow :=
  ({0,1} : Finset ℤ).product
    (Finset.univ.image (fun r : Fin (2*p.strip) => (r.val : ℤ)+1-(p.strip : ℤ)))

private theorem interiorLowEdges_eq (p : DetuningRegime) : interiorLowEdges p = p.lowEdges := by
  apply Finset.ext
  intro e
  constructor
  · intro he
    obtain ⟨hn,hr⟩ := Finset.mem_product.mp he
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hr
    have hLt := r.isLt
    exact Finset.mem_product.mpr ⟨hn,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  · intro he
    obtain ⟨hn,hr⟩ := Finset.mem_product.mp he
    obtain ⟨hLo,hHi⟩ := Finset.mem_Icc.mp hr
    let r : Fin (2*p.strip) := ⟨(e.2-1+(p.strip : ℤ)).toNat,by omega⟩
    exact Finset.mem_product.mpr ⟨hn,Finset.mem_image.mpr ⟨r,Finset.mem_univ _,by dsimp [r]; omega⟩⟩

def lowRowResponseNat (p : DetuningRegime) (x : DetuningRow → ℕ) (i : DetuningRow) : ℕ :=
  if i.2.natAbs ≤ p.strip+1 then
    ∑ e ∈ interiorLowEdges p, ∑ a : ForceOffset, ∑ b : ForceOffset,
      let u := forceInput (e.1-2,e.2-1) b
      let v := forceInput e a
      let w := p.lowPlacement e.2 (p.forceInputGrid (e.1-2,e.2-1) b) (p.forceInputGrid e a)
      (if u = i then w*x v else 0)+(if v = i then w*x u else 0)
  else 0

theorem lowRowResponseNat_eq_layers (p : DetuningRegime) (x : DetuningRow → ℕ) (i : DetuningRow)
    (hi : i.2.natAbs ≤ p.strip+1) :
    p.lowRowResponseNat x i =
      ∑ n ∈ ({0,1} : Finset ℤ), ∑ r ∈ p.lowVerticalLayers, ∑ a : ForceOffset, ∑ b : ForceOffset,
        let u := forceInput (n-2,r-1) b
        let v := forceInput (n,r) a
        let w := p.lowPlacement r (p.forceInputGrid (n-2,r-1) b) (p.forceInputGrid (n,r) a)
        (if u = i then w*x v else 0)+(if v = i then w*x u else 0) := by
  unfold lowRowResponseNat
  rw [ite_eq_left hi,p.interiorLowEdges_eq,lowEdges]
  exact Finset.sum_product _ _ _

theorem lowRowResponseNat_eq_zero (p : DetuningRegime) (x : DetuningRow → ℕ) (i : DetuningRow)
    (hi : ¬ i.2.natAbs ≤ p.strip+1) : p.lowRowResponseNat x i = 0 := by
  unfold lowRowResponseNat
  exact ite_eq_right hi

private theorem weighted_lowListRow (L : List LowPlacement) (i : DetuningRow) (x : DetuningRow → ℝ) :
    (∑' j : DetuningRow, (L.map (fun t => if t.1 = (i,j) then t.2 else 0)).sum * x j) =
      (L.map (fun t => if t.1.1 = i then t.2*x t.1.2 else 0)).sum := by
  let S := (L.map (fun t => t.1.2)).toFinset
  have hOff (j : DetuningRow) (hj : j ∉ S) :
      (L.map (fun t => if t.1 = (i,j) then t.2 else 0)).sum*x j = 0 := by
    rw [show (L.map (fun t => if t.1 = (i,j) then t.2 else 0)).sum = 0 by
      apply List.sum_eq_zero
      intro a ha
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      apply ite_eq_right
      intro e
      apply hj
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,congrArg Prod.snd e⟩), zero_mul]
  rw [tsum_eq_sum hOff]
  have hSum (L : List LowPlacement) :
      (∑ j ∈ S, (L.map (fun t => if t.1 = (i,j) then t.2 else 0)).sum*x j) =
        (L.map (fun t => ∑ j ∈ S, (if t.1 = (i,j) then t.2 else 0)*x j)).sum := by
    induction L with
    | nil => simp
    | cons t L ih => simp [List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
  rw [hSum]
  congr 1
  apply List.map_congr_left
  intro t ht
  have hMem : t.1.2 ∈ S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)
  rw [Finset.sum_eq_single_of_mem t.1.2 hMem]
  · simp [Prod.ext_iff]
  · intro j _ hj
    rw [ite_eq_right (fun e => hj (congrArg Prod.snd e).symm),zero_mul]

private theorem listSum_flatMap_map {α β : Type*} (L : List α) (F : α → List β) (g : β → ℝ) :
    ((L.flatMap F).map g).sum = (L.map (fun a => ((F a).map g).sum)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

private theorem listSum_toList {α : Type*} (S : Finset α) (f : α → ℝ) :
    (S.toList.map f).sum = ∑ a ∈ S, f a := by
  classical
  rw [← List.sum_toFinset _ S.nodup_toList, Finset.toList_toFinset]

private theorem lowRowResponse_eq_double (p : DetuningRegime) (x : DetuningRow → ℝ)
    (i : DetuningRow) :
    (∑' j, p.roundedLowWeight i j*x j) =
      ∑ e ∈ p.lowEdges, ∑ a : ForceOffset, ∑ b : ForceOffset,
        let t := p.baseLowPlacement e a b
        (if t.1.1 = i then t.2*x t.1.2 else 0)+(if t.1.2 = i then t.2*x t.1.1 else 0) := by
  unfold roundedLowWeight
  rw [weighted_lowListRow]
  unfold roundedLowPlacements
  simp only [List.map_append,List.sum_append,List.map_map]
  unfold baseLowPlacements
  simp_rw [listSum_flatMap_map]
  simp only [List.map_map, Function.comp_def]
  simp_rw [listSum_toList, Finset.sum_add_distrib]
  rfl

theorem roundedLowWeight_row_eq_response (p : DetuningRegime) (x : DetuningRow → ℕ)
    (i : DetuningRow) :
    (∑' j, p.roundedLowWeight i j*(x j : ℝ)) = (p.lowRowResponseNat x i : ℝ)/100000000 := by
  rw [p.lowRowResponse_eq_double]
  unfold lowRowResponseNat
  rw [p.interiorLowEdges_eq]
  split
  · simp only [Nat.cast_sum, Nat.cast_add, Finset.sum_div, add_div]
    refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_)))
    by_cases hU : (p.baseLowPlacement e a b).1.1 = i <;>
      by_cases hV : (p.baseLowPlacement e a b).1.2 = i <;>
      simp only [baseLowPlacement] at hU hV <;>
      simp [baseLowPlacement,hU,hV] <;> ring
  · rename_i hi
    simp only [Nat.cast_zero, zero_div]
    apply Finset.sum_eq_zero
    intro e he
    have hLayers := (p.mem_lowVerticalLayers e.2).mp (Finset.mem_product.mp he).2
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    have hu := forceInput_vertical_le_one (e.1-2,e.2-1) b
    have hv := forceInput_vertical_le_one e a
    dsimp only at hu hv
    have h1 : forceInput (e.1-2,e.2-1) b ≠ i := by
      intro h
      rw [h] at hu
      omega
    have h2 : forceInput e a ≠ i := by
      intro h
      rw [h] at hv
      omega
    have h1' : (p.baseLowPlacement e a b).1.1 ≠ i := h1
    have h2' : (p.baseLowPlacement e a b).1.2 ≠ i := h2
    simp only [ite_eq_right h1',ite_eq_right h2',add_zero]

end PeriodicAcoustic.Class65.DetuningRegime
