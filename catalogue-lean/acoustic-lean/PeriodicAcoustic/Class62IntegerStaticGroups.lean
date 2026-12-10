import PeriodicAcoustic.Class62HighIntegerRounding

/-! Cache the fixed horizontal-key geometry at the zero vertical layer. -/

namespace PeriodicAcoustic.Class62

def translateHighKey (v : ℤ) (k : HorizontalLaurentKey) : HorizontalLaurentKey :=
  ((k.1.1,v+k.1.2),(k.2.1.1,v+k.2.1.2),k.2.2)

theorem translateHighKey_zero (k : HorizontalLaurentKey) : translateHighKey 0 k = k := by
  obtain ⟨⟨n,u⟩,⟨m,v⟩,h⟩ := k
  simp [translateHighKey]

theorem translateHighKey_add (v u : ℤ) (k : HorizontalLaurentKey) :
    translateHighKey v (translateHighKey u k) = translateHighKey (v+u) k := by
  obtain ⟨⟨n,a⟩,⟨m,b⟩,h⟩ := k
  simp [translateHighKey,add_assoc]

theorem translateHighKey_injective (v : ℤ) : Function.Injective (translateHighKey v) := by
  intro a b h
  have he := congrArg (translateHighKey (-v)) h
  simpa only [translateHighKey_add,neg_add_cancel,translateHighKey_zero] using he

theorem localFastHighKey_translate (p : DetuningRow) (s : HighLaurentSlot) :
    localFastHighKey p s = translateHighKey p.2 (localFastHighKey (p.1,0) s) := by
  unfold localFastHighKey
  rw [highSlotKey_translate s (highSlotVerticalAt s p),
    highSlotKey_translate s (highSlotVerticalAt s (p.1,0))]
  let k := highSlotKey s 0
  change ((k.1.1,p.2-k.1.2+k.1.2),(k.2.1.1,p.2-k.1.2+k.2.1.2),k.2.2) =
    ((k.1.1,p.2+(0-k.1.2+k.1.2)),(k.2.1.1,p.2+(0-k.1.2+k.2.1.2)),k.2.2)
  exact Prod.ext (Prod.ext rfl (by dsimp only; omega))
    (Prod.ext (Prod.ext rfl (by dsimp only; omega)) rfl)

private theorem eraseDups_map_injective {I J : Type*} [BEq I] [LawfulBEq I] [BEq J] [LawfulBEq J]
    (f : I → J) (hf : Function.Injective f) (L : List I) :
    (L.map f).eraseDups = L.eraseDups.map f := by
  cases L with
  | nil => rfl
  | cons a L =>
      simp only [List.map_cons,List.eraseDups_cons,List.filter_map]
      have he : ((fun b => !(b == f a)) ∘ f) = fun b => !(b == a) := by
        funext b
        change (!(f b == f a)) = (!(b == a))
        by_cases hb : b = a
        · simp [hb]
        · have h' : f b ≠ f a := fun h => hb (hf h)
          simp [hb,h']
      rw [he,eraseDups_map_injective f hf]
termination_by L.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem localFastHighKeys_translate (p : DetuningRow) :
    localFastHighKeys p = (localFastHighKeys (p.1,0)).map (translateHighKey p.2) := by
  unfold localFastHighKeys
  have hm : (localFastHighSlots p).map (localFastHighKey p) =
      ((localFastHighSlots (p.1,0)).map (localFastHighKey (p.1,0))).map (translateHighKey p.2) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro s _
    exact localFastHighKey_translate p s
  rw [hm, eraseDups_map_injective _ (translateHighKey_injective _)]

def highLocalStaticSlots (n : ℤ) (k : HorizontalLaurentKey) : List (ℤ × DetuningIntegerComplex) :=
  ((localFastHighSlots (n,0)).filter (fun s => decide (localFastHighKey (n,0) s = k))).map
    fun s => ((highSlotKey s 0).1.2,highSlotIntNumerator s)

def highLocalStaticGroups (n : ℤ) : List (HorizontalLaurentKey × List (ℤ × DetuningIntegerComplex)) :=
  (localFastHighKeys (n,0)).map fun k => (k,highLocalStaticSlots n k)

def highLocalStaticInt (strip : ℕ) (v : ℤ) (a : ℤ × DetuningIntegerComplex) : DetuningIntegerComplex :=
  let r := v-a.1
  if r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip then 0
  else detuningIntScale (highLocalComplement v a.1) a.2

private theorem list_sum_filter_eq_sum_ite {ι M : Type*} [AddMonoid M]
    (L : List ι) (P : ι → Prop) [DecidablePred P] (F : ι → M) :
    ((L.filter fun s => decide (P s)).map F).sum = (L.map fun s => if P s then F s else 0).sum := by
  induction L with
  | nil => rfl
  | cons s L ih =>
      by_cases h : P s <;> simp [h,ih]

theorem highLocalStaticInt_sum_eq (strip : ℕ) (p : DetuningRow) (k : HorizontalLaurentKey) :
    ((highLocalStaticSlots p.1 k).map (highLocalStaticInt strip p.2)).sum =
      localFastHighIntNumerator strip p (translateHighKey p.2 k) := by
  unfold highLocalStaticSlots localFastHighIntNumerator
  rw [List.map_map]
  rw [list_sum_filter_eq_sum_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  unfold highLocalSlotInt highLocalStaticInt
  dsimp only
  rw [localFastHighKey_translate p s]
  by_cases h : localFastHighKey (p.1,0) s = k
  · simp [h]
  · have h' : translateHighKey p.2 (localFastHighKey (p.1,0) s) ≠ translateHighKey p.2 k :=
      fun he => h ((translateHighKey_injective p.2) he)
    simp [h,h']

def highLocalStaticRounded (strip : ℕ) (v : ℤ) (L : List (ℤ × DetuningIntegerComplex)) : ℕ :=
  ceilSqrt (roundUpQuotient (100 * detuningIntSquare ((L.map (highLocalStaticInt strip v)).sum))
    ((highLocalDenominator v).natAbs^2))

theorem highLocalStaticRounded_eq (strip : ℕ) (p : DetuningRow) (k : HorizontalLaurentKey) :
    highLocalStaticRounded strip p.2 (highLocalStaticSlots p.1 k) =
      highLocalIntRounded strip p (translateHighKey p.2 k) := by
  unfold highLocalStaticRounded highLocalIntRounded
  rw [highLocalStaticInt_sum_eq]

def localStaticHighRowResponse (g : DetuningGrid) (x : Array ℕ) (i : ℕ) : ℕ :=
  let p := g.row i
  ((highLocalStaticGroups p.1).map fun a =>
    highLocalStaticRounded g.strip p.2 a.2*x.getD (g.index (translateHighKey p.2 a.1).2.1) 0).sum

theorem localStaticHighRowResponse_eq (g : DetuningGrid) (x : Array ℕ) (i : ℕ) :
    localStaticHighRowResponse g x i = localIntegerHighRowResponse g x i := by
  unfold localStaticHighRowResponse localIntegerHighRowResponse highLocalStaticGroups
  dsimp only
  rw [localFastHighKeys_translate (g.row i),List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  change highLocalStaticRounded g.strip (g.row i).2 (highLocalStaticSlots (g.row i).1 k)*
    x.getD (g.index (translateHighKey (g.row i).2 k).2.1) 0 =
    highLocalIntRounded g.strip (g.row i) (translateHighKey (g.row i).2 k)*
      x.getD (g.index (translateHighKey (g.row i).2 k).2.1) 0
  rw [highLocalStaticRounded_eq]

end PeriodicAcoustic.Class62

