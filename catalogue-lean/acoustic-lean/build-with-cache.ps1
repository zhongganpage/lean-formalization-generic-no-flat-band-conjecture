param([Parameter(Mandatory)][string]$MathlibRoot)

$ErrorActionPreference = 'Stop'
$publicRoot = (Resolve-Path -LiteralPath $MathlibRoot).Path
$lock = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'lake-manifest.json') -Raw | ConvertFrom-Json
$pin = (Get-Content -LiteralPath (Join-Path $PSScriptRoot 'lean-toolchain') -Raw).Trim()
if ((Get-Content -LiteralPath (Join-Path $publicRoot 'lean-toolchain') -Raw).Trim() -ne $pin) {
    throw 'The public cache and this package require different Lean toolchains.'
}

# Pass path overrides to Lake after checking every checkout against the portable lockfile.
$packages = foreach ($dep in $lock.packages) {
    $dir = if ($dep.name -eq 'mathlib') {
        $publicRoot
    } else {
        Join-Path (Join-Path $publicRoot '.lake/packages') $dep.name
    }
    $commit = & git --git-dir (Join-Path $dir '.git') rev-parse HEAD
    if ($LASTEXITCODE -ne 0 -or $commit -ne $dep.rev) {
        throw "Cached revision does not match the package lock for $($dep.name)."
    }
    [ordered]@{
        type = 'path'
        name = $dep.name
        scope = $dep.scope
        inherited = $dep.inherited
        manifestFile = $dep.manifestFile
        configFile = $dep.configFile
        dir = $dir
    }
}

$lakeDirectory = Join-Path $PSScriptRoot '.lake'
[IO.Directory]::CreateDirectory($lakeDirectory) | Out-Null
$override = [ordered]@{ version = $lock.version; packages = @($packages) }
$json = $override | ConvertTo-Json -Depth 5
[IO.File]::WriteAllText((Join-Path $lakeDirectory 'public-cache.json'), $json)
Push-Location -LiteralPath $PSScriptRoot
try {
    & lake '--packages=.lake/public-cache.json' build
    if ($LASTEXITCODE -ne 0) { throw 'Library build failed.' }
    & lake '--packages=.lake/public-cache.json' env lean Audit.lean
    if ($LASTEXITCODE -ne 0) { throw 'Theorem audit failed.' }
} finally {
    Pop-Location
}
