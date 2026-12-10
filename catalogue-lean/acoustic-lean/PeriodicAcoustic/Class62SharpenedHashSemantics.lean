import PeriodicAcoustic.Class62CombinedLaurentBound
import Std.Data.HashMap.Lemmas

/-! The original executable HashMap combines exactly the same terms as
the physical Laurent expansion, at the same encoded horizontal frequency. -/

namespace PeriodicAcoustic.Class62

abbrev EncodedLaurentKey := ℕ × ℕ × ℤ

def encodedLaurentKey (g : DetuningGrid) (t : HorizontalLaurentTerm) : EncodedLaurentKey :=
  (g.index t.1,g.index t.2.1,t.2.2.1)

def combinedEncodedCoefficient (g : DetuningGrid) (L : List HorizontalLaurentTerm)
    (k : EncodedLaurentKey) : GaussianRat :=
  (L.map fun t => if encodedLaurentKey g t = k then t.2.2.2 else 0).sum

private def termInGrid (g : DetuningGrid) (t : HorizontalLaurentTerm) : Bool :=
  g.contains t.1 && g.contains t.2.1

private def addLaurentTerm (g : DetuningGrid) (Y : SharpenedCoefficients)
    (t : HorizontalLaurentTerm) : SharpenedCoefficients :=
  addSharpenedCoefficient g t.1 t.2.1 t.2.2.1 t.2.2.2 Y

private theorem addLaurentTerm_getD (g : DetuningGrid) (Y : SharpenedCoefficients)
    (t : HorizontalLaurentTerm) (k : EncodedLaurentKey) :
    (addLaurentTerm g Y t).getD k 0 =
      Y.getD k 0 + if termInGrid g t ∧ encodedLaurentKey g t = k then t.2.2.2 else 0 := by
  unfold addLaurentTerm addSharpenedCoefficient termInGrid encodedLaurentKey
  split
  · rename_i hg
    rw [Std.HashMap.getD_insert]
    by_cases hk : (g.index t.1,g.index t.2.1,t.2.2.1) = k
    · subst k
      simp [hg]
    · simp [hg, hk]
  · rename_i hg
    simp [hg]

private theorem fold_addLaurentTerm_getD (g : DetuningGrid) (L : List HorizontalLaurentTerm)
    (Y : SharpenedCoefficients) (k : EncodedLaurentKey) :
    (L.foldl (addLaurentTerm g) Y).getD k 0 =
      Y.getD k 0 + combinedEncodedCoefficient g (L.filter (termInGrid g)) k := by
  induction L generalizing Y with
  | nil => simp [combinedEncodedCoefficient]
  | cons t L ih =>
      rw [List.foldl_cons, ih, addLaurentTerm_getD]
      by_cases ht : termInGrid g t = true
      · simp [combinedEncodedCoefficient, ht, add_assoc]
      · simp [combinedEncodedCoefficient, ht]

private theorem forIn_yield_eq_foldl {I S : Type} (L : List I) (f : S → I → S) (s : S) :
    (ForIn.forIn (m := Id) L s (fun i x => pure (ForInStep.yield (f x i)))) = L.foldl f s := by
  induction L generalizing s with
  | nil => rfl
  | cons i L ih =>
      rw [List.forIn_cons]
      exact ih (f s i)

private theorem addOrientedCrossing_eq_fold (g : DetuningGrid) (i j : DetuningRow)
    (x : GaussianRat) (Y : SharpenedCoefficients) :
    addOrientedCrossing g i j x Y = (orientedSharpenedTerms i j x).foldl (addLaurentTerm g) Y := by
  let f (W : SharpenedCoefficients) (t : DetuningRow × ℤ × GaussianRat) :=
    addSharpenedCoefficient g t.1 j (-t.2.1) (star t.2.2*x) W
  let h (W : SharpenedCoefficients) (t : DetuningRow × ℤ × GaussianRat) :=
    addSharpenedCoefficient g i t.1 t.2.1 (-(x*t.2.2)) W
  change (ForIn.forIn (m := Id) (sharpenedAxialRow j)
    (ForIn.forIn (m := Id) (sharpenedAxialRow i) Y (fun t W => pure (ForInStep.yield (f W t))))
      (fun t W => pure (ForInStep.yield (h W t)))) = _
  rw [forIn_yield_eq_foldl, forIn_yield_eq_foldl]
  unfold orientedSharpenedTerms
  rw [List.foldl_append, List.foldl_map, List.foldl_map]
  rfl

private def sharpenedUnfilteredTerms (g : DetuningGrid) : List HorizontalLaurentTerm :=
  (List.range 4).flatMap fun (n0 : ℕ) =>
    (List.range (g.width+1)).flatMap fun (r0 : ℕ) =>
      let n := (n0 : ℤ)-1
      let r := (r0 : ℤ)-(g.radius : ℤ)
      if r.natAbs ≤ g.strip ∧ (r-1).natAbs ≤ g.strip then []
      else
        let x := sharpenedCrossingEntry n r
        orientedSharpenedTerms (n,r) (n-2,r-1) x ++
          orientedSharpenedTerms (n-2,r-1) (n,r) (-star x)

private theorem sharpenedCommutatorCoefficients_eq_fold (g : DetuningGrid) :
    sharpenedCommutatorCoefficients g =
      (sharpenedUnfilteredTerms g).foldl (addLaurentTerm g) ∅ := by
  unfold sharpenedCommutatorCoefficients sharpenedUnfilteredTerms
  simp only [Id.run_bind, Id.run_pure]
  change (ForIn.forIn (m := Id) (List.range 4) (∅ : SharpenedCoefficients)
    (fun (n : ℕ) Y => pure (ForInStep.yield
      ((ForIn.forIn (m := Id) (List.range (g.width+1)) Y (fun (r : ℕ) W =>
        let a := (n : ℤ)-1
        let b := (r : ℤ)-(g.radius : ℤ)
        if (!(decide (b.natAbs ≤ g.strip) && decide ((b-1).natAbs ≤ g.strip))) = true then
          let x := sharpenedCrossingEntry a b
          pure (ForInStep.yield (addOrientedCrossing g (a-2,b-1) (a,b) (-star x)
            (addOrientedCrossing g (a,b) (a-2,b-1) x W)))
        else pure (ForInStep.yield W))).run)))) = _
  rw [forIn_yield_eq_foldl, List.foldl_flatMap]
  congr 1
  funext Y n
  let step (r : ℕ) (W : SharpenedCoefficients) :=
    let a := (n : ℤ)-1
    let b := (r : ℤ)-(g.radius : ℤ)
    if (!(decide (b.natAbs ≤ g.strip) && decide ((b-1).natAbs ≤ g.strip))) = true then
      let x := sharpenedCrossingEntry a b
      addOrientedCrossing g (a-2,b-1) (a,b) (-star x)
        (addOrientedCrossing g (a,b) (a-2,b-1) x W)
    else W
  have hStep :
      (fun (r : ℕ) (W : SharpenedCoefficients) =>
        let a := (n : ℤ)-1
        let b := (r : ℤ)-(g.radius : ℤ)
        if (!(decide (b.natAbs ≤ g.strip) && decide ((b-1).natAbs ≤ g.strip))) = true then
          let x := sharpenedCrossingEntry a b
          (pure (ForInStep.yield (addOrientedCrossing g (a-2,b-1) (a,b) (-star x)
            (addOrientedCrossing g (a,b) (a-2,b-1) x W))) : Id (ForInStep SharpenedCoefficients))
        else pure (ForInStep.yield W)) =
        (fun r W => pure (ForInStep.yield (step r W))) := by
    funext r W
    dsimp only [step]
    split <;> rfl
  rw [hStep, forIn_yield_eq_foldl, List.foldl_flatMap]
  simp only [Id.run]
  congr 1
  funext W r
  by_cases hm : ((↑r - ↑g.radius : ℤ).natAbs ≤ g.strip ∧
      (↑r - ↑g.radius - 1 : ℤ).natAbs ≤ g.strip)
  · simp [step, hm]
  · simp [step, hm, List.foldl_append, addOrientedCrossing_eq_fold]

/-- Reading any coefficient from the original sparse generator gives the
sum of all physical Laurent placements at that key. A zero coefficient
can be absent from the map or result from exact cancellation. -/
theorem sharpenedCommutatorCoefficients_getD_eq_combinedPhysical (g : DetuningGrid)
    (k : EncodedLaurentKey) :
    (sharpenedCommutatorCoefficients g).getD k 0 =
      combinedEncodedCoefficient g (sharpenedPhysicalHighTerms g) k := by
  rw [sharpenedCommutatorCoefficients_eq_fold, fold_addLaurentTerm_getD,
    Std.HashMap.getD_empty, zero_add]
  rfl

end PeriodicAcoustic.Class62

