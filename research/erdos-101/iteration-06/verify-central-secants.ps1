param(
  [Parameter(Mandatory = $true)][string]$FormalConjectures,
  [Parameter(Mandatory = $true)][string]$RegistryLib,
  [Parameter(Mandatory = $true)][string]$BuildDirectory,
  [switch]$ComponentsOnly,
  [switch]$ReuseComponents
)

$ErrorActionPreference = 'Stop'
$formalDirectory = (Resolve-Path -LiteralPath $FormalConjectures).Path
$registryDirectory = (Resolve-Path -LiteralPath $RegistryLib).Path
New-Item -ItemType Directory -Path $BuildDirectory -Force | Out-Null
$extraLib = (Resolve-Path -LiteralPath $BuildDirectory).Path
$savedLeanPath = $env:LEAN_PATH

Push-Location $formalDirectory
try {
  $searchPaths = @(lake env | Where-Object { $_.StartsWith('LEAN_PATH=') })
  if ($LASTEXITCODE -ne 0 -or $searchPaths.Count -ne 1) { throw 'Lake did not provide a Lean search path.' }
  $env:LEAN_PATH = @($extraLib, $registryDirectory, $searchPaths[0].Substring(10)) -join [IO.Path]::PathSeparator

  foreach ($relative in @('SecantCurves.lean', 'modeles/RadialGeometry.lean', 'geometrie/SecantEnergy.lean')) {
    $source = Join-Path $PSScriptRoot $relative
    $sourceRoot = Split-Path -Parent $source
    $output = Join-Path $extraLib (([IO.Path]::GetFileNameWithoutExtension($source)) + '.olean')
    if ($ReuseComponents) {
      if (!(Test-Path -LiteralPath $output -PathType Leaf)) { throw "Missing compiled component $output." }
      continue
    }
    lean "-DwarningAsError=true" "--root=$sourceRoot" -o $output $source
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
  }
  if (!$ComponentsOnly) {
    foreach ($relative in @('CentralSecantDisproof.lean', 'CentralSecantRepair.lean')) {
      lean "-DwarningAsError=true" (Join-Path $PSScriptRoot $relative)
      if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    }
  }
} finally {
  $env:LEAN_PATH = $savedLeanPath
  Pop-Location
}
