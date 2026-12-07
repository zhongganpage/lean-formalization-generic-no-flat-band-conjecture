<#
.SYNOPSIS
Checks the Lean sources using a prebuilt package cache.

.PARAMETER Lean
Path to the pinned Lean executable, or the name of an executable on PATH.

.PARAMETER PackagesRoot
Path to a Lake packages directory whose dependencies are already compiled.
Their object files are read from each package's .lake/build/lib/lean directory.

.PARAMETER Module
Optional list of Lean module names to check, including their project dependencies.
The default is to check every FlatBands module.

.PARAMETER Plan
Prints the module order without elaborating the sources.

.EXAMPLE
./check-offline.ps1 -Lean C:/lean/bin/lean.exe -PackagesRoot D:/cache/.lake/packages -Module FlatBands.Comparison
#>
[CmdletBinding()]
param(
    [Parameter(Mandatory)]
    [string] $Lean,

    [Parameter(Mandatory)]
    [string] $PackagesRoot,

    [string[]] $Module,

    [switch] $Plan
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
$leanBinary = if (Test-Path -LiteralPath $Lean -PathType Leaf) {
    (Resolve-Path -LiteralPath $Lean).Path
} else {
    (Get-Command -Name $Lean -CommandType Application).Source
}
$packagesDirectory = (Resolve-Path -LiteralPath $PackagesRoot).Path
$projectDirectory = $PSScriptRoot
$checkDirectory = Join-Path $projectDirectory '.lake/check'

$pin = (Get-Content -LiteralPath (Join-Path $projectDirectory 'lean-toolchain') -Raw).Trim()
if ($pin -notmatch ':v(.+)$') {
    throw "Cannot determine the pinned Lean release from $pin."
}
$pinnedVersion = $Matches[1]
$versionOutput = & $leanBinary --short-version
if ($LASTEXITCODE -ne 0) {
    throw "Cannot read the version of $leanBinary."
}
$installedVersion = ($versionOutput -join ' ').Trim()
if ($installedVersion -ne $pinnedVersion) {
    throw "Expected Lean $pinnedVersion, found $installedVersion at $leanBinary."
}

$manifest = Get-Content -LiteralPath (Join-Path $projectDirectory 'lake-manifest.json') -Raw |
    ConvertFrom-Json
$packageLibs = foreach ($package in $manifest.packages) {
    $lib = Join-Path (Join-Path $packagesDirectory $package.name) '.lake/build/lib/lean'
    if (Test-Path -LiteralPath $lib -PathType Container) {
        $lib
    } elseif ($package.name -eq 'mathlib') {
        throw "Missing compiled mathlib directory $lib."
    }
}

$sources = @(Get-ChildItem -LiteralPath (Join-Path $projectDirectory 'FlatBands') -Recurse -Filter '*.lean' -File)
$rootSource = Join-Path $projectDirectory 'FlatBands.lean'
if (Test-Path -LiteralPath $rootSource -PathType Leaf) {
    $sources += Get-Item -LiteralPath $rootSource
}
$modules = @{}
$objects = @{}
foreach ($source in $sources) {
    $relative = $source.FullName.Substring($projectDirectory.Length + 1)
    $relativeObject = [IO.Path]::ChangeExtension($relative, 'olean')
    $objectPath = [IO.Path]::GetFullPath((Join-Path $checkDirectory $relativeObject))
    $modulePath = $relative.Substring(0, $relative.Length - $source.Extension.Length)
    $moduleName = $modulePath -replace '[\\/]', '.'
    $modules[$moduleName] = $objectPath
    $objects[$objectPath] = @{ Source = $relative; Name = $moduleName }
    New-Item -ItemType Directory -Path (Split-Path -Parent $objectPath) -Force | Out-Null
}

if (-not $Module) {
    $Module = @($modules.Keys | Sort-Object)
}

$states = @{}
function Check-Module([string] $ObjectPath) {
    $entry = $objects[$ObjectPath]
    if ($states[$ObjectPath] -eq 'Done') {
        return
    }
    if ($states[$ObjectPath] -eq 'Visiting') {
        throw "Import cycle through $($entry.Name)."
    }

    $states[$ObjectPath] = 'Visiting'
    $dependencies = & $leanBinary --deps $entry.Source
    if ($LASTEXITCODE -ne 0) {
        throw "Cannot read imports of $($entry.Name). Check that the package cache is complete."
    }
    foreach ($dependency in $dependencies) {
        $path = [IO.Path]::GetFullPath($dependency)
        if ($objects.ContainsKey($path)) {
            Check-Module $path
        } elseif (-not (Test-Path -LiteralPath $path -PathType Leaf)) {
            throw "Missing object file $path imported by $($entry.Name)."
        }
    }

    if ($Plan) {
        Write-Output $entry.Name
    } else {
        Write-Host "Checking $($entry.Name)"
        & $leanBinary -o $ObjectPath $entry.Source
        if ($LASTEXITCODE -ne 0) {
            throw "Lean failed to check $($entry.Name)."
        }
    }
    $states[$ObjectPath] = 'Done'
}

$previousLeanPath = $env:LEAN_PATH
Push-Location -LiteralPath $projectDirectory
try {
    $env:LEAN_PATH = (@($checkDirectory) + @($packageLibs)) -join [IO.Path]::PathSeparator
    foreach ($name in $Module) {
        if (-not $modules.ContainsKey($name)) {
            throw "Unknown project module $name."
        }
        Check-Module $modules[$name]
    }
} finally {
    $env:LEAN_PATH = $previousLeanPath
    Pop-Location
}
