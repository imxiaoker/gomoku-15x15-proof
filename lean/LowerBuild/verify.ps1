param(
    [string] $UpperLib = '',
    [switch] $Replay
)
$ErrorActionPreference = 'Stop'
$previousPath = $env:LEAN_PATH
$root = Split-Path -Parent $PSScriptRoot
Push-Location -LiteralPath $root
try {
    $lib = Join-Path $PSScriptRoot '.lake\build\lib\lean'
    $parentLib = Join-Path $root '.lake\build\lib\lean'
    if ($UpperLib) {
        $UpperLib = (Resolve-Path -LiteralPath $UpperLib).Path
        foreach ($file in 'Upper.olean', 'ClassAudit.olean') {
            if (-not (Test-Path -LiteralPath (Join-Path $UpperLib $file) -PathType Leaf)) {
                throw "Required upper-bound module missing: $file"
            }
        }
    }
    python.exe -B LowerAudit/scan.py
    if ($LASTEXITCODE) { throw 'Source audit failed' }
    lake.exe -d LowerBuild --no-cache -R build +Lower19.Result19
    if ($LASTEXITCODE) { throw 'Lower-bound build failed' }
    $env:LEAN_PATH = "$lib;$parentLib"
    $audit = Join-Path $lib 'LowerAudit'
    $null = New-Item -ItemType Directory -Force -Path $audit
    lean.exe -o (Join-Path $audit 'Audit19.olean') LowerAudit/Audit19.lean
    if ($LASTEXITCODE) { throw 'Lower-bound audit failed' }
    $target = 'Lower19.Result19'
    if ($UpperLib) {
        $env:LEAN_PATH = "$lib;$UpperLib"
        $joint = Join-Path $lib 'Bounds19'
        $null = New-Item -ItemType Directory -Force -Path $joint
        lean.exe -o (Join-Path $joint 'Joint.olean') Bounds19/Joint.lean
        if ($LASTEXITCODE) { throw 'Joint theorem build failed' }
        lean.exe LowerAudit/AuditJoint.lean
        if ($LASTEXITCODE) { throw 'Joint audit failed' }
        $target = 'Bounds19.Joint'
    }
    if ($Replay) {
        leanchecker.exe --fresh -v $target
        if ($LASTEXITCODE) { throw "Kernel replay failed for $target" }
    }
} finally {
    $env:LEAN_PATH = $previousPath
    Pop-Location
}
