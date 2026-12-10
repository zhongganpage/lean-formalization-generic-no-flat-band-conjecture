import PeriodicAcoustic.Class52IntervalPanels
open PeriodicAcoustic.Class52 PeriodicAcoustic.Class52.IntervalReplay
def appendReplay (line : String) : IO Unit :=
  IO.FS.withFile ".lake/Class52PanelReplayOrdered-progress.log" .append fun out => do
    out.putStrLn line
    out.flush
def main : IO Unit := do
  let rows : List (Fin 14) := [3,4,6,5,9,8,7,10,1,0,11,12,13]
  let mut failures := 0
  for i in rows do
    let r := windowRow i
    appendReplay s!"row {i.val + 1}: {r.matrixSize} modes"
    for whole in [false,true] do
      let start ← IO.monoMsNow
      appendReplay s!"row {i.val + 1} lower={whole}: started"
      match replayPanelReport r whole with
      | .error j =>
        failures := failures + 1
        appendReplay s!"row {i.val + 1} lower={whole}: sign ambiguous at pivot {j}"
      | .ok p =>
        let accepted := checkPanelReport r whole p
        if !accepted then failures := failures + 1
        appendReplay s!"row {i.val + 1} lower={whole}: {repr p}, pass {accepted}, elapsed {(← IO.monoMsNow) - start}ms"
  appendReplay s!"failures {failures}"
  if failures ≠ 0 then throw (IO.userError "source replay failed")
