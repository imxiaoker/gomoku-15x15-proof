param([string] $Program = (Join-Path $PSScriptRoot '.lake\build\bin\check19.exe'), [string] $Arguments = '')
$ErrorActionPreference = 'Stop'
$info = [Diagnostics.ProcessStartInfo]::new((Resolve-Path -LiteralPath $Program).Path, $Arguments)
$info.UseShellExecute = $false
$info.CreateNoWindow = $true
$info.RedirectStandardOutput = $true
$info.RedirectStandardError = $true
$watch = [Diagnostics.Stopwatch]::StartNew()
$p = [Diagnostics.Process]::Start($info)
$errors = $p.StandardError.ReadToEndAsync()
$peak = [long]0
try {
    while ($true) {
        $line = $p.StandardOutput.ReadLine()
        if ($null -eq $line) { break }
        $p.Refresh()
        $peak = [Math]::Max($peak, $p.PeakWorkingSet64)
        Write-Output $line
    }
    $p.WaitForExit()
    $watch.Stop()
    $p.Refresh()
    $peak = [Math]::Max($peak, $p.PeakWorkingSet64)
    if ($errors.Result) { Write-Output $errors.Result }
    [pscustomobject]@{
        WallSeconds = $watch.Elapsed.TotalSeconds
        CpuSeconds = $p.TotalProcessorTime.TotalSeconds
        PeakWorkingSetBytes = $peak
        ExitCode = $p.ExitCode
    } | ConvertTo-Json -Compress
    if ($p.ExitCode) { throw "exit $($p.ExitCode)" }
} finally { $p.Dispose() }
