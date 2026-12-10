import PeriodicAcoustic.Class52IntervalPanels

open PeriodicAcoustic.Class52 PeriodicAcoustic.Class52.IntervalReplay

def appendProfile (line : String) : IO Unit := do
  IO.FS.withFile ".lake/Class52PanelReplaySmoke-progress.log" .append fun out => do
    out.putStrLn line
    out.flush

def main : IO Unit := do
  let r := windowRow 2
  appendProfile "started"
  let n := (panelLabels r).size
  appendProfile s!"labels {n}"
  for whole in [false,true] do
    let start ← IO.monoMsNow
    let initial := panelInitialTriangle r whole
    appendProfile s!"initialized lower={whole}, entries {initial.size}, elapsed {(← IO.monoMsNow) - start}ms"
    match replay n initial with
    | .error j => appendProfile s!"ambiguous at pivot {j}"
    | .ok pivots =>
      let p := panelReport pivots
      appendProfile s!"replayed lower={whole}, result {repr p}, pass {checkPanelReport r whole p}, elapsed {(← IO.monoMsNow) - start}ms"
