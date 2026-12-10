import PeriodicAcoustic.Class62PreliminaryProjection

/-! The original imperative sparse-row loops as a list of separately
rounded placements. The lists preserve the original order and duplicates. -/

namespace PeriodicAcoustic.Class62

open private placeSymmetric forceRow from PeriodicAcoustic.Class62PreliminaryCertificate

abbrev PreliminaryPlacement := DetuningRow × DetuningRow × ℕ

def preliminaryPlace (g : DetuningGrid) (R : DetuningSparseRows) (t : PreliminaryPlacement) : DetuningSparseRows :=
  placeSymmetric g t.1 t.2.1 t.2.2 R

def preliminaryProcedurePairsWith (g : DetuningGrid) (force : DetuningRow → List (DetuningRow × ℕ))
    (n r : ℤ) : List PreliminaryPlacement :=
  let a := (n,r)
  let b := (n-2,r-1)
  let U := force a
  let V := force b
  if r.natAbs ≤ g.strip ∧ (r-1).natAbs ≤ g.strip then
    U.flatMap fun u => V.map fun v =>
      (u.1,v.1,lowStripPlacement g n r u.2 v.2)
  else (U.map fun u => (u.1,b,exteriorPlacement n r u.2)) ++
    (V.map fun v => (v.1,a,exteriorPlacement n r v.2))

def preliminaryProcedurePlacementsWith (g : DetuningGrid) (force : DetuningRow → List (DetuningRow × ℕ)) :
    List PreliminaryPlacement :=
  (List.range 4).flatMap fun n : ℕ =>
    (List.range (g.width+1)).flatMap fun r : ℕ =>
      preliminaryProcedurePairsWith g force ((n : ℤ)-1) ((r : ℤ)-g.radius)

private theorem preliminaryForIn_eq_foldl {I S : Type} (L : List I) (f : S → I → S) (s : S) :
    (ForIn.forIn (m := Id) L s (fun i x => pure (ForInStep.yield (f x i)))) =
      L.foldl f s := by
  exact List.forIn_pure_yield_eq_foldl (fun i x => f x i) s

private def preliminaryProcedureCrossingStep (g : DetuningGrid) (n r : ℤ) (R : DetuningSparseRows) :
    Id (ForInStep DetuningSparseRows) :=
  let a := (n,r)
  let b := (n-2,r-1)
  let U := forceRow g a
  let V := forceRow g b
  if r.natAbs ≤ g.strip && (r-1).natAbs ≤ g.strip then do
    let mut R := R
    for (p,x) in U do
      for (q,y) in V do
        R := placeSymmetric g p q (lowStripPlacement g n r x y) R
    pure (.yield R)
  else do
    let mut R := R
    for (p,x) in U do
      R := placeSymmetric g p b (exteriorPlacement n r x) R
    for (q,y) in V do
      R := placeSymmetric g q a (exteriorPlacement n r y) R
    pure (.yield R)

private theorem preliminaryProcedureCrossingStep_eq_fold (g : DetuningGrid) (n r : ℤ) (R : DetuningSparseRows) :
    preliminaryProcedureCrossingStep g n r R = pure (.yield
      ((preliminaryProcedurePairsWith g (forceRow g) n r).foldl (preliminaryPlace g) R)) := by
  unfold preliminaryProcedureCrossingStep preliminaryProcedurePairsWith
  dsimp only
  by_cases h : r.natAbs ≤ g.strip ∧ (r-1).natAbs ≤ g.strip
  · let U := forceRow g (n,r)
    let V := forceRow g (n-2,r-1)
    simp only [h, and_self, ite_true]
    change pure (ForInStep.yield (ForIn.forIn (m := Id) U R
      (fun u W => pure (.yield (ForIn.forIn (m := Id) V W
        (fun v X => pure (.yield (preliminaryPlace g X
          (u.1,v.1,lowStripPlacement g n r u.2 v.2))))))))) = _
    simp only [preliminaryForIn_eq_foldl, List.foldl_flatMap, List.foldl_map]
    rfl
  · let U := forceRow g (n,r)
    let V := forceRow g (n-2,r-1)
    have hBool : ¬ (decide (r.natAbs ≤ g.strip) &&
        decide ((r-1).natAbs ≤ g.strip)) = true := by simpa using h
    simp only [hBool, ite_false, h]
    change pure (ForInStep.yield (ForIn.forIn (m := Id) V
      (ForIn.forIn (m := Id) U R (fun u W => pure (.yield
        (preliminaryPlace g W (u.1,(n-2,r-1),exteriorPlacement n r u.2)))))
      (fun v X => pure (.yield (preliminaryPlace g X (v.1,(n,r),exteriorPlacement n r v.2)))))) = _
    simp only [preliminaryForIn_eq_foldl, List.foldl_append, List.foldl_map]
    rfl

set_option maxRecDepth 8000 in
private theorem preliminarySparseRows_eq_placementFold (g : DetuningGrid) :
    preliminarySparseRows g =
      (preliminaryProcedurePlacementsWith g (forceRow g)).foldl (preliminaryPlace g)
        (Array.replicate g.size []) := by
  unfold preliminarySparseRows preliminaryProcedurePlacementsWith
  simp only [Id.run_bind, Id.run_pure]
  change ForIn.forIn (m := Id) (List.range 4) (Array.replicate g.size [])
    (fun (n : ℕ) R => pure (.yield (ForIn.forIn (m := Id) (List.range (g.width+1)) R
      (fun (r : ℕ) W => preliminaryProcedureCrossingStep g ((n : ℤ)-1)
        ((r : ℤ)-g.radius) W)))) = _
  simp only [preliminaryProcedureCrossingStep_eq_fold, preliminaryForIn_eq_foldl, List.foldl_flatMap]

theorem preliminaryRows_eq_placementFold :
    preliminaryRows =
      (preliminaryProcedurePlacementsWith preliminaryGrid (forceRow preliminaryGrid)).foldl
        (preliminaryPlace preliminaryGrid) (Array.replicate preliminaryGrid.size []) :=
  preliminarySparseRows_eq_placementFold preliminaryGrid

#print axioms preliminaryRows_eq_placementFold

end PeriodicAcoustic.Class62
