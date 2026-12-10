import PeriodicAcoustic.Class62RowLocalLowArithmetic

/-! The same pure row evaluator filters the fixed finite slot table once
by the output axial label before combining coefficients. -/

namespace PeriodicAcoustic.Class62

def localFastHighSlots (p : DetuningRow) : List HighLaurentSlot :=
  highLaurentSlots.filter fun s => decide ((highSlotKey s 0).1.1 = p.1)

def localFastHighKey (p : DetuningRow) (s : HighLaurentSlot) : HorizontalLaurentKey :=
  highSlotKey s (highSlotVerticalAt s p)

def localFastHighKeys (p : DetuningRow) : List HorizontalLaurentKey :=
  ((localFastHighSlots p).map (localFastHighKey p)).eraseDups

private theorem localFastHighKey_output (p : DetuningRow) (s : HighLaurentSlot) :
    (localFastHighKey p s).1 = p ↔ (highSlotKey s 0).1.1 = p.1 := by
  rcases p with ⟨n,r⟩
  unfold localFastHighKey
  rw [highSlotKey_translate]
  simp only [highSlotVerticalAt, sub_add_cancel, Prod.mk.injEq, and_true]

theorem localFastHighKeys_eq (p : DetuningRow) : localFastHighKeys p = localHighKeys p := by
  unfold localFastHighKeys localFastHighSlots localHighKeys
  rw [List.filter_map]
  congr 2
  apply congrArg (fun pred => highLaurentSlots.filter pred)
  funext s
  change decide ((highSlotKey s 0).1.1 = p.1) = decide ((localFastHighKey p s).1 = p)
  by_cases h : (highSlotKey s 0).1.1 = p.1
  · have h' := (localFastHighKey_output p s).mpr h
    simp only [h,h',decide_true]
  · have h' : (localFastHighKey p s).1 ≠ p := fun hp => h ((localFastHighKey_output p s).mp hp)
    simp only [h,h',decide_false]

def localFastHighCoefficient (strip : ℕ) (p : DetuningRow) (k : HorizontalLaurentKey) : GaussianRat :=
  ((localFastHighSlots p).map fun s =>
    if localFastHighKey p s = k then highSlotCoefficient strip s (highSlotVerticalAt s p)
    else 0).sum

private theorem list_sum_map_filter_of_zero {I M : Type*} [AddMonoid M]
    (L : List I) (P : I → Bool) (f : I → M) (h : ∀ i ∈ L, P i = false → f i = 0) :
    ((L.filter P).map f).sum = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
      have hL := ih (fun j hj => h j (by simp [hj]))
      by_cases hi : P i = true
      · simp [hi,hL]
      · have hi' : P i = false := Bool.eq_false_of_not_eq_true hi
        simp [hi',hL,h i (by simp) hi']

theorem localFastHighCoefficient_eq (strip : ℕ) (p : DetuningRow) (k : HorizontalLaurentKey)
    (hk : k.1 = p) : localFastHighCoefficient strip p k = localHighCoefficient strip k := by
  unfold localFastHighCoefficient localHighCoefficient localFastHighSlots
  rw [hk]
  apply list_sum_map_filter_of_zero
  intro s _ hs
  apply ite_eq_right
  intro he
  have hout : (localFastHighKey p s).1 = p := (congrArg Prod.fst he).trans hk
  have h1 := (localFastHighKey_output p s).mp hout
  simp [h1] at hs

def localFastHighRowResponse (g : DetuningGrid) (x : Array ℕ) (i : ℕ) : ℕ :=
  let p := g.row i
  ((localFastHighKeys p).map fun k =>
    sharpenedRoundedModulus (localFastHighCoefficient g.strip p k) * x.getD (g.index k.2.1) 0).sum

theorem localFastHighRowResponse_eq (g : DetuningGrid) (x : Array ℕ) (i : ℕ) :
    localFastHighRowResponse g x i = localHighRowResponse g x i := by
  unfold localFastHighRowResponse localHighRowResponse
  dsimp only
  rw [localFastHighKeys_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  rw [localFastHighCoefficient_eq _ _ _ ((mem_localHighKeys_iff _ _).mp hk).1]

def checkLocalFastSharpenedRow (x : Array ℕ) (i : ℕ) : Bool :=
  decide (10*(localLowRowResponse sharpenedGrid x i + localFastHighRowResponse sharpenedGrid x i) ≤
    989344*signedWeightMilli (sharpenedGrid.row i).1*x.getD i 0)

theorem checkLocalFastSharpenedRow_eq (x : Array ℕ) (i : ℕ) :
    checkLocalFastSharpenedRow x i = checkLocalSharpenedRow x i := by
  unfold checkLocalFastSharpenedRow checkLocalSharpenedRow localSharpenedRowResponse
  exact congrArg (fun b : ℕ => decide
    (10*(localLowRowResponse sharpenedGrid x i+b) ≤
      989344*signedWeightMilli (sharpenedGrid.row i).1*x.getD i 0))
    (localFastHighRowResponse_eq sharpenedGrid x i)

end PeriodicAcoustic.Class62

