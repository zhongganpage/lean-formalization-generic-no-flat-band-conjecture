#Requires -Version 7.4
param([Parameter(Mandatory)][string]$Output)

$ErrorActionPreference = 'Stop'
$inputPath = Join-Path $PSScriptRoot 'Class49-middle-decoded.txt'
$expectedHash = 'E50E28FA61F0A03EB19081182F99C4941A6732C9A1740200CBF5D2DFD1D0FA80'
if ((Get-FileHash -LiteralPath $inputPath -Algorithm SHA256).Hash -ne $expectedHash) {
    throw 'The decoded Class 65 interval table differs from the archived source.'
}

$rows = [Collections.Generic.List[object]]::new()
$expectedStart = 1238
foreach ($line in [IO.File]::ReadLines($inputPath)) {
    if ([string]::IsNullOrWhiteSpace($line)) { continue }
    $fields = [int[]]($line -split ' ')
    if ($fields.Length -ne 4 -or $fields[0] -ne $expectedStart -or $fields[1] -le $fields[0]) {
        throw "Invalid interval record: $line"
    }
    $rows.Add($fields)
    $expectedStart = $fields[1]
}
if ($rows.Count -ne 7484 -or $expectedStart -ne 1264102) {
    throw 'Unexpected Class 65 table coverage.'
}

$out = [Collections.Generic.List[string]]::new()
foreach ($line in @(
    'import PeriodicAcoustic.Class65MiddleWindowSchema', '',
    '/-! Literal Class 65 middle-window rows and their exact closed coverage.',
    'Exported from the archived decoded table with SHA-256',
    'E50E28FA61F0A03EB19081182F99C4941A6732C9A1740200CBF5D2DFD1D0FA80. -/', '',
    'namespace PeriodicAcoustic.Class65', '',
    'set_option maxRecDepth 20000', 'set_option maxHeartbeats 0', ''
)) { $out.Add($line) }

$chunkLength = 128
$names = [Collections.Generic.List[string]]::new()
$facts = [Collections.Generic.List[string]]::new()
for ($start = 0; $start -lt $rows.Count; $start += $chunkLength) {
    $chunk = ('middleChunk{0:00}' -f [Math]::Floor($start/$chunkLength))
    $fact = $chunk + '_validated'
    $end = [Math]::Min($start + $chunkLength, $rows.Count)
    $names.Add($chunk)
    $facts.Add($fact)
    $out.Add("private def $chunk : List MiddleWindowRow := [")
    $analytic = 0
    for ($i = $start; $i -lt $end; $i++) {
        $r = $rows[$i]
        if ($r[2] -lt 0) { $analytic++ }
        $sep = if ($i + 1 -eq $end) { '' } else { ',' }
        $out.Add("  ⟨$($r[0]),$($r[1]),$($r[2]),$($r[3])⟩$sep")
    }
    $length = $end - $start
    $out.Add(']')
    $out.Add('')
    $out.Add("private theorem $fact :")
    $out.Add("    middleChainEnd $($rows[$start][0]) $chunk = some $($rows[$end-1][1]) ∧")
    $out.Add("    $chunk.length = $length ∧")
    $out.Add("    $chunk.countP MiddleWindowRow.isAnalytic = $analytic ∧")
    $out.Add("    $chunk.countP (fun r => !r.isAnalytic) = $($length-$analytic) ∧")
    $out.Add("    $chunk.all MiddleWindowRow.fieldsValid = true := by")
    $out.Add('  decide +kernel')
    $out.Add('')
}
$out.Add('def middleWindowRows : List MiddleWindowRow :=')
for ($i = 0; $i -lt $names.Count; $i += 5) {
    $end = [Math]::Min($i+5,$names.Count)
    $tail = if ($end -lt $names.Count) { ' ++' } else { '' }
    $out.Add('  ' + [string]::Join(' ++ ', $names[$i..($end-1)]) + $tail)
}
$out.Add('')

function Write-Check([string]$Name, [string]$Statement, [string]$Rewrite, [string]$Projection) {
    $out.Add("theorem $Name :")
    $out.Add("    $Statement := by")
    $out.Add("  simp only [$Rewrite,")
    $chunkFacts = $facts | ForEach-Object { $_ + $Projection }
    for ($j = 0; $j -lt $chunkFacts.Count; $j += 4) {
        $end = [Math]::Min($j+4,$chunkFacts.Count)
        $tail = if ($end -lt $chunkFacts.Count) { ',' } else { ']' }
        $out.Add('    ' + [string]::Join(', ', $chunkFacts[$j..($end-1)]) + $tail)
    }
    $out.Add('')
}
Write-Check 'middleWindowRows_chainEnd' 'middleChainEnd 1238 middleWindowRows = some 1264102' 'middleWindowRows, middleChainEnd_append, Option.bind_some' '.1'
Write-Check 'middleWindowRows_length' 'middleWindowRows.length = 7484' 'middleWindowRows, List.length_append, Nat.reduceAdd' '.2.1'
Write-Check 'middleWindowRows_analyticCount' 'middleWindowRows.countP MiddleWindowRow.isAnalytic = 162' 'middleWindowRows, List.countP_append, Nat.reduceAdd' '.2.2.1'
Write-Check 'middleWindowRows_inertiaCount' 'middleWindowRows.countP (fun r => !r.isAnalytic) = 7322' 'middleWindowRows, List.countP_append, Nat.reduceAdd' '.2.2.2.1'
Write-Check 'middleWindowRows_fieldsValid' 'middleWindowRows.all MiddleWindowRow.fieldsValid = true' 'middleWindowRows, List.all_append, Bool.true_and' '.2.2.2.2'

foreach ($line in @(
    'theorem exists_middleWindowRow_of_energy (e : ℝ)',
    '    (he : e ∈ Set.Icc (1238/100) (1264102/100)) :',
    '    ∃ r ∈ middleWindowRows, e ∈ r.energies := by',
    '  apply exists_middleWindowRow_of_chainEnd middleWindowRows _ 1238 1264102',
    '    middleWindowRows_chainEnd e he',
    '  intro h',
    '  have hn := middleWindowRows_length',
    '  rw [h] at hn',
    '  contradiction', '',
    'end PeriodicAcoustic.Class65'
)) { $out.Add($line) }

[IO.File]::WriteAllLines($Output, $out, [Text.UTF8Encoding]::new($false))
