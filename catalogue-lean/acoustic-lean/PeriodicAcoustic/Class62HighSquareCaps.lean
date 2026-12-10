import PeriodicAcoustic.Class62FullyCachedChecker

/-! Verify supplied upper bounds for the cached high entries using exact
integer multiplication. This avoids reducing a square root for each entry. -/

namespace PeriodicAcoustic.Class62

theorem roundUpQuotient_le_iff_mul {p q k : ℕ} (hq : 0 < q) :
    roundUpQuotient p q ≤ k ↔ p ≤ q*k := by
  refine ⟨fun h => (le_mul_roundUpQuotient p q hq).trans (Nat.mul_le_mul_left q h), ?_⟩
  intro h
  have hsplit := Nat.mod_add_div p q
  unfold roundUpQuotient
  by_cases hz : p % q = 0
  · rw [ite_eq_left hz,add_zero]
    by_contra! hgt
    have hmul := Nat.mul_lt_mul_of_pos_left hgt hq
    omega
  · rw [ite_eq_right hz]
    by_contra! hgt
    have hmul := Nat.mul_le_mul_left q (show k ≤ p/q by omega)
    omega

theorem highLocalStaticRounded_le_iff_squared_cap (strip : ℕ) (v : ℤ)
    (slots : List (ℤ × DetuningIntegerComplex)) (cap : ℕ) :
    highLocalStaticRounded strip v slots ≤ cap ↔
      100 * detuningIntSquare ((slots.map (highLocalStaticInt strip v)).sum) ≤
        (highLocalDenominator v).natAbs^2 * cap^2 := by
  rw [highLocalStaticRounded,ceilSqrt_le_iff]
  exact roundUpQuotient_le_iff_mul
    (pow_pos (Int.natAbs_pos.mpr (highLocalDenominator_ne_zero v)) 2)

/-- A cached static high group together with an outward integer bound. -/
abbrev HighStaticCappedGroup :=
  (HorizontalLaurentKey × List (ℤ × DetuningIntegerComplex)) × ℕ

def highStaticGroupCapValid (strip : ℕ) (v : ℤ) (t : HighStaticCappedGroup) : Prop :=
  100 * detuningIntSquare ((t.1.2.map (highLocalStaticInt strip v)).sum) ≤
    (highLocalDenominator v).natAbs^2 * t.2^2

instance (strip : ℕ) (v : ℤ) (t : HighStaticCappedGroup) :
    Decidable (highStaticGroupCapValid strip v t) := by
  unfold highStaticGroupCapValid
  infer_instance

def squareCappedHighResponse (g : DetuningGrid) (x : Array ℕ) (v : ℤ)
    (groups : List HighStaticCappedGroup) : ℕ :=
  (groups.map fun t => t.2 * x.getD (g.index (translateHighKey v t.1.1).2.1) 0).sum

theorem localTableHighRowResponse_le_of_squareCaps (g : DetuningGrid) (x : Array ℕ) (i : ℕ)
    (hAxial : i/g.width < 10) (groups : List HighStaticCappedGroup)
    (hKeys : groups.map Prod.fst = highLocalGroupTable ⟨i/g.width,hAxial⟩)
    (hCaps : ∀ t ∈ groups, highStaticGroupCapValid g.strip (g.row i).2 t) :
    localTableHighRowResponse g x i ≤ squareCappedHighResponse g x (g.row i).2 groups := by
  unfold localTableHighRowResponse squareCappedHighResponse
  dsimp only
  rw [dite_eq_left hAxial,← hKeys,List.map_map]
  apply List.sum_le_sum
  intro t ht
  exact Nat.mul_le_mul_right _
    ((highLocalStaticRounded_le_iff_squared_cap g.strip (g.row i).2 t.1.2 t.2).mpr
      (hCaps t ht))

def checkSharpenedSquareCaps (x : Array ℕ) (i : ℕ) (groups : List HighStaticCappedGroup) : Bool :=
  let p := sharpenedGrid.row i
  groups.all (fun t => decide (highStaticGroupCapValid sharpenedGrid.strip p.2 t)) &&
    decide (10*(localCachedLowRowResponse x i + squareCappedHighResponse sharpenedGrid x p.2 groups) ≤
      989344*signedWeightMilli p.1*x.getD i 0)

theorem checkCachedSharpenedRow_of_squareCaps (x : Array ℕ) (i : ℕ)
    (hAxial : i/sharpenedGrid.width < 10) (groups : List HighStaticCappedGroup)
    (hKeys : groups.map Prod.fst = highLocalGroupTable ⟨i/sharpenedGrid.width,hAxial⟩)
    (hCheck : checkSharpenedSquareCaps x i groups = true) :
    checkCachedSharpenedRow x i = true := by
  simp only [checkSharpenedSquareCaps,Bool.and_eq_true] at hCheck
  unfold checkCachedSharpenedRow
  apply decide_eq_true
  have highBound := localTableHighRowResponse_le_of_squareCaps sharpenedGrid x i hAxial groups hKeys
    (fun t ht => of_decide_eq_true (List.all_eq_true.mp hCheck.1 t ht))
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _) highBound)).trans
    (of_decide_eq_true hCheck.2)

end PeriodicAcoustic.Class62

