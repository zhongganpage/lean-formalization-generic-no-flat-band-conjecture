param(
  [Parameter(Mandatory)] [ValidateRange(0,9)] [int] $Axial,
  [Parameter(Mandatory)] [ValidateRange(0,58)] [int] $FirstLocal,
  [ValidateRange(1,59)] [int] $Count = 5,
  [ValidateRange(512,4096)] [int] $MemoryMiB = 3072,
  [ValidateRange(15,180)] [int] $MaxSeconds = 120
)
$ErrorActionPreference = 'Stop'
if ($FirstLocal + $Count -gt 59) { throw 'The batch exceeds the source axial slice' }
$artifactDir = $PSScriptRoot
$project = (Resolve-Path -LiteralPath (Join-Path $artifactDir '../../acoustic-lean')).Path
$first = 63 * $Axial + $FirstLocal + 2
$last = $first + $Count - 1
$stem = "Class62LiteralRows${first}To${last}"
$source = Join-Path $artifactDir ($stem + '.lean')
$log = Join-Path $artifactDir ($stem + '.log')
$coverage = Join-Path $artifactDir 'coverage.tsv'
$generator = Join-Path $artifactDir 'Class62GenerateRows.js'
$utf8 = [Text.UTF8Encoding]::new($false)
[Console]::OutputEncoding = $utf8

Push-Location -LiteralPath $project
try {
  $generated = @(& node $generator $Axial $FirstLocal $Count)
  if ($LASTEXITCODE -ne 0) { throw "Could not generate $stem" }
  [IO.File]::WriteAllLines($source,[string[]]$generated,$utf8)
  $proofRoot = Join-Path $project '.lake/class62-proof-artifacts'
  $moduleDir = Join-Path $proofRoot 'Class62LiteralRowProofs'
  [IO.Directory]::CreateDirectory($moduleDir) | Out-Null
  $moduleSource = Join-Path $moduleDir ($stem + '.lean')
  $proofBinary = Join-Path $moduleDir ($stem + '.olean')
  Copy-Item -LiteralPath $source -Destination $moduleSource
  $packageCache = (Get-Content -Raw -LiteralPath '.lake/public-cache.json' | ConvertFrom-Json).packages
  $pathParts = @((Join-Path $project '.lake/build/lib/lean')) +
    @($packageCache | ForEach-Object { Join-Path $_.dir '.lake/build/lib/lean' })
  $lean = 'C:/Users/dell/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/bin/lean.exe'
  $start = [Diagnostics.ProcessStartInfo]::new()
  $start.FileName = $lean
  $start.WorkingDirectory = $project
  $start.UseShellExecute = $false
  $start.CreateNoWindow = $true
  $start.RedirectStandardOutput = $true
  $start.RedirectStandardError = $true
  $start.StandardOutputEncoding = $utf8
  $start.StandardErrorEncoding = $utf8
  $start.Environment['LEAN_PATH'] = $pathParts -join ';'
  $start.Environment['LEAN_NUM_THREADS'] = '1'
  foreach ($arg in @('-j','1','-M',[string]$MemoryMiB,"--root=$proofRoot",'-o',$proofBinary,$moduleSource)) {
    $start.ArgumentList.Add($arg)
  }

  $watch = [Diagnostics.Stopwatch]::StartNew()
  $child = [Diagnostics.Process]::Start($start)
  $stdout = $child.StandardOutput.ReadToEndAsync()
  $stderr = $child.StandardError.ReadToEndAsync()
  if (!$child.WaitForExit($MaxSeconds*1000)) {
    $child.Kill($true)
    $child.WaitForExit()
    $watch.Stop()
    [IO.File]::WriteAllText($log,$stdout.Result+$stderr.Result+"`nBound exceeded ($MaxSeconds seconds).`n",$utf8)
    throw "$stem reached the $MaxSeconds second process bound"
  }
  $watch.Stop()
  $contents = $stdout.Result + $stderr.Result
  [IO.File]::WriteAllText($log,$contents,$utf8)
  $code = $child.ExitCode
  $child.Dispose()
  if ($code -ne 0) { throw "Lean exited $code for $stem. See $log" }
  if (!(Test-Path -LiteralPath $proofBinary -PathType Leaf)) { throw "Missing proof leaf $proofBinary" }
  if ($contents -match '(?im)\b(?:warning|error)(?:\(|:)') { throw "Diagnostic output in $log" }
  $endpoint = [regex]::Escape("'PeriodicAcoustic.Class62.sharpenedSourceRows${first}To${last}'")
  $axioms = [regex]::Match($contents,"(?s)$endpoint depends on axioms:\s*\[([^\]]*)\]")
  if (!$axioms.Success) { throw "Missing endpoint axiom audit in $log" }
  $allowed = @('propext','Classical.choice','Quot.sound')
  foreach ($name in ($axioms.Groups[1].Value -split ',')) {
    if ($name.Trim() -notin $allowed) { throw "Unexpected axiom $name" }
  }

  $sourceHash = (Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash
  $logHash = (Get-FileHash -LiteralPath $log -Algorithm SHA256).Hash
  $seconds = $watch.Elapsed.TotalSeconds.ToString('F3',[Globalization.CultureInfo]::InvariantCulture)
  $rowIds = ($first..$last) -join ','
  $columns = @($rowIds,$Axial,$Count,$seconds,$MemoryMiB,$sourceHash,$logHash,
    [IO.Path]::GetFileName($source),[IO.Path]::GetFileName($log))
  if (!(Test-Path -LiteralPath $coverage)) {
    [IO.File]::WriteAllText($coverage,("row_indices`taxial_index`tcount`tseconds`tmemory_mib`tsource_sha256`tlog_sha256`tsource`tlog`n"),$utf8)
  }
  $existingRows = @([IO.File]::ReadAllLines($coverage) | Where-Object {
    !$_.StartsWith($rowIds + "`t",[StringComparison]::Ordinal)
  })
  $nextCoverage = $coverage + '.tmp'
  [IO.File]::WriteAllLines($nextCoverage,[string[]]($existingRows + @($columns -join "`t")),$utf8)
  [IO.File]::Move($nextCoverage,$coverage,$true)
  [pscustomobject]@{
    first=$first; last=$last; rows=$Count; seconds=$seconds; memoryMiB=$MemoryMiB;
    source_sha256=$sourceHash; log_sha256=$logHash; source=$source; log=$log
  } | ConvertTo-Json -Compress
  Write-Output $contents.Trim()
} finally {
  Pop-Location
}

