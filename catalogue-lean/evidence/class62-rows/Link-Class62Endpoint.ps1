param(
  [ValidateRange(512,4096)] [int] $MemoryMiB = 3072,
  [ValidateRange(15,180)] [int] $MaxSeconds = 120
)
$ErrorActionPreference = 'Stop'
$evidence = $PSScriptRoot
$project = (Resolve-Path -LiteralPath (Join-Path $evidence '../../acoustic-lean')).Path
$proofRoot = Join-Path $project '.lake/class62-proof-artifacts'
$moduleDir = Join-Path $proofRoot 'Class62LiteralRowProofs'
[IO.Directory]::CreateDirectory($moduleDir) | Out-Null
$utf8 = [Text.UTF8Encoding]::new($false)
[Console]::OutputEncoding = $utf8
$assembler = Join-Path $evidence 'Class62AssembleRows.js'
$packages = (Get-Content -Raw -LiteralPath (Join-Path $project '.lake/public-cache.json') | ConvertFrom-Json).packages
$searchPath = (@($proofRoot, (Join-Path $project '.lake/build/lib/lean')) +
  @($packages | ForEach-Object { Join-Path $_.dir '.lake/build/lib/lean' })) -join ';'
$lean = 'C:/Users/dell/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/bin/lean.exe'

function Test-StandardLeanAudit([string] $Text) {
  if ($Text -match '(?im)\b(?:warning|error)(?:\(|:)') { return $false }
  $audits = [regex]::Matches($Text,'(?s)depends on axioms:\s*\[([^\]]*)\]')
  if ($audits.Count -eq 0) { return $false }
  foreach ($audit in $audits) {
    foreach ($axiom in ($audit.Groups[1].Value -split ',')) {
      if ($axiom.Trim() -notin @('propext','Classical.choice','Quot.sound')) { return $false }
    }
  }
  return $true
}

function Compile-ProofModule([string] $Source, [string] $Log) {
  $stem = [IO.Path]::GetFileNameWithoutExtension($Source)
  $proof = Join-Path $moduleDir ($stem + '.olean')
  $localSource = Join-Path $moduleDir ($stem + '.lean')
  if ((Test-Path -LiteralPath $proof -PathType Leaf) -and
      (Test-Path -LiteralPath $localSource -PathType Leaf) -and
      (Get-FileHash -LiteralPath $localSource -Algorithm SHA256).Hash -eq
        (Get-FileHash -LiteralPath $Source -Algorithm SHA256).Hash -and
      (Test-Path -LiteralPath $Log -PathType Leaf) -and
      (Test-StandardLeanAudit ([IO.File]::ReadAllText($Log)))) {
    return
  }
  Copy-Item -LiteralPath $Source -Destination $localSource
  $start = [Diagnostics.ProcessStartInfo]::new()
  $start.FileName = $lean
  $start.WorkingDirectory = $project
  $start.UseShellExecute = $false
  $start.CreateNoWindow = $true
  $start.RedirectStandardOutput = $true
  $start.RedirectStandardError = $true
  $start.StandardOutputEncoding = $utf8
  $start.StandardErrorEncoding = $utf8
  $start.Environment['LEAN_PATH'] = $searchPath
  $start.Environment['LEAN_NUM_THREADS'] = '1'
  foreach ($arg in @('-j','1','-M',[string]$MemoryMiB,"--root=$proofRoot",'-o',$proof,$localSource)) {
    $start.ArgumentList.Add($arg)
  }
  $watch = [Diagnostics.Stopwatch]::StartNew()
  $child = [Diagnostics.Process]::Start($start)
  $stdout = $child.StandardOutput.ReadToEndAsync()
  $stderr = $child.StandardError.ReadToEndAsync()
  $exceeded = !$child.WaitForExit($MaxSeconds*1000)
  if ($exceeded) {
    $child.Kill($true)
    $child.WaitForExit()
  }
  $watch.Stop()
  $text = $stdout.Result + $stderr.Result
  $code = $child.ExitCode
  $child.Dispose()
  [IO.File]::WriteAllText($Log,$text,$utf8)
  if ($exceeded) { throw "$stem reached the $MaxSeconds second process bound" }
  if ($code -ne 0 -or !(Test-StandardLeanAudit $text)) {
    throw "Lean verification or standard axiom audit failed for $stem. See $Log"
  }
  Write-Output "$stem checked in $($watch.Elapsed.TotalSeconds) s"
}

$summaryText = @(& node $assembler summary)
if ($LASTEXITCODE -ne 0) { throw 'The literal evidence table did not verify' }
$summary = $summaryText | ConvertFrom-Json
if ($summary.checked -ne 590) { throw 'The exact endpoint requires all 590 row proofs' }

$coverage = Import-Csv -LiteralPath (Join-Path $evidence 'coverage.tsv') -Delimiter "`t"
foreach ($row in $coverage) {
  $proofSource = Join-Path $evidence $row.source
  $name = [IO.Path]::GetFileNameWithoutExtension($proofSource)
  $proof = Join-Path $moduleDir ($name+'.olean')
  $localSource = Join-Path $moduleDir ($name+'.lean')
  if ((Test-Path -LiteralPath $proof -PathType Leaf) -and
      (Test-Path -LiteralPath $localSource -PathType Leaf) -and
      (Get-FileHash -LiteralPath $localSource -Algorithm SHA256).Hash -eq $row.source_sha256) {
    continue
  }
  Compile-ProofModule -Source $proofSource -Log (Join-Path $moduleDir ($name+'.link.log'))
}
foreach ($axis in 0..9) {
  $stem = "Class62VerifiedAxial${axis}"
  $source = Join-Path $evidence ($stem+'.lean')
  $lines = @(& node $assembler axis $axis)
  if ($LASTEXITCODE -ne 0) { throw "Could not assemble axial index $axis" }
  [IO.File]::WriteAllLines($source,[string[]]$lines,$utf8)
  Compile-ProofModule -Source $source -Log (Join-Path $evidence ($stem+'.log'))
}
$endpointSource = Join-Path $evidence 'Class62VerifiedEndpoint.lean'
$endpointLog = Join-Path $evidence 'Class62VerifiedEndpoint.log'
$endLines = @(& node $assembler endpoint)
if ($LASTEXITCODE -ne 0) { throw 'Could not assemble the exact Class62 endpoint' }
[IO.File]::WriteAllLines($endpointSource,[string[]]$endLines,$utf8)
Compile-ProofModule -Source $endpointSource -Log $endpointLog
Get-Content -Encoding utf8 -LiteralPath $endpointLog

