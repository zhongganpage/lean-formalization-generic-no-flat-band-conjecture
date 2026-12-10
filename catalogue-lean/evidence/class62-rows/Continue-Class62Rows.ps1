param(
  [int[]] $Axes = (0..9),
  [ValidateRange(1,10)] [int] $ChunkSize = 10,
  [ValidateRange(1,12)] [int] $MaxChunks = 12,
  [ValidateRange(512,4096)] [int] $MemoryMiB = 3072,
  [ValidateRange(15,180)] [int] $MaxSeconds = 120
)
$ErrorActionPreference = 'Stop'
if (@($Axes | Where-Object { $_ -lt 0 -or $_ -ge 10 }).Count) {
  throw 'Axial indices must be in 0 through 9'
}
$assemble = Join-Path $PSScriptRoot 'Class62AssembleRows.js'
$check = Join-Path $PSScriptRoot 'Check-Class62Rows.ps1'
$summaryOutput = @(& node $assemble summary)
if ($LASTEXITCODE -ne 0) { throw 'The saved evidence table failed validation' }
$summary = $summaryOutput | ConvertFrom-Json
$processed = 0
foreach ($axis in ($Axes | Select-Object -Unique)) {
  $missing = @($summary.axisCounts[$axis].missing)
  for ($offset=0; $offset -lt $missing.Count -and $processed -lt $MaxChunks;) {
    $first = $missing[$offset]
    $count = 1
    while ($count -lt $ChunkSize -and $offset+$count -lt $missing.Count -and
        $missing[$offset+$count] -eq $first+$count) {
      $count += 1
    }
    $local = $first - (63*$axis+2)
    & $check -Axial $axis -FirstLocal $local -Count $count -MemoryMiB $MemoryMiB -MaxSeconds $MaxSeconds
    $offset += $count
    $processed += 1
  }
}
$updatedOutput = @(& node $assemble summary)
if ($LASTEXITCODE -ne 0) { throw 'The updated evidence table failed validation' }
$updated = $updatedOutput | ConvertFrom-Json
Write-Output ("Class62 coverage {0}/{1} after {2} bounded chunks." -f $updated.checked,$updated.required,$processed)

