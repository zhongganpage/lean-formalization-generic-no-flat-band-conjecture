import PeriodicAcoustic.Class62IntegerGroupTable

/-! Each checked row accesses the frozen axial group table and uses only
exact integer arithmetic in its own incident vertical layers. -/

namespace PeriodicAcoustic.Class62

def localTableHighRowResponse (g : DetuningGrid) (x : Array ℕ) (i : ℕ) : ℕ :=
  let p := g.row i
  let a := i/g.width
  if ha : a < 10 then
    ((highLocalGroupTable ⟨a,ha⟩).map fun t =>
      highLocalStaticRounded g.strip p.2 t.2*x.getD (g.index (translateHighKey p.2 t.1).2.1) 0).sum
  else localIntegerHighRowResponse g x i

theorem localTableHighRowResponse_eq (g : DetuningGrid) (x : Array ℕ) (i : ℕ) :
    localTableHighRowResponse g x i = localIntegerHighRowResponse g x i := by
  unfold localTableHighRowResponse
  dsimp only
  split
  · rename_i h
    rw [highLocalGroupTable_eq, ← localStaticHighRowResponse_eq]
    rfl
  · rfl

def checkTableSharpenedRow (x : Array ℕ) (i : ℕ) : Bool :=
  decide (10*(localLowRowResponse sharpenedGrid x i + localTableHighRowResponse sharpenedGrid x i) ≤
    989344*signedWeightMilli (sharpenedGrid.row i).1*x.getD i 0)

theorem checkTableSharpenedRow_eq (x : Array ℕ) (i : ℕ) :
    checkTableSharpenedRow x i = checkLocalSharpenedRow x i := by
  rw [← checkIntegerSharpenedRow_eq]
  unfold checkTableSharpenedRow checkIntegerSharpenedRow
  exact congrArg (fun b : ℕ => decide
    (10*(localLowRowResponse sharpenedGrid x i+b) ≤
      989344*signedWeightMilli (sharpenedGrid.row i).1*x.getD i 0))
    (localTableHighRowResponse_eq sharpenedGrid x i)

end PeriodicAcoustic.Class62

