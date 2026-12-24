param([switch]$Clean)
$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = '1'
    & lean --version
    if ($LASTEXITCODE -ne 0) { throw 'Lean toolchain unavailable.' }
    if ($Clean) {
        # Only the project build products, not dependencies.
        if (Test-Path '.lake/build/lib/lean/Steiner') {
            Remove-Item -Recurse -Force '.lake/build/lib/lean/Steiner'
        }
        Get-ChildItem '.lake/build/lib/lean' -Filter 'Steiner.olean*' -ErrorAction SilentlyContinue |
            Remove-Item -Force
    }
    New-Item -Force -ItemType Directory '.lake/build/lib/lean/Steiner' | Out-Null
    $modules = @('Model','Connectivity','Boundary','Layering','Marks','Chains','ChainGeometry','ChainLayers','Joining','Targets','Packing','Models','Capacity','Traces','Assign','Recursion','Parts','Ordinary','Weighted','Fractional','Main','Directed')
    foreach ($module in $modules) {
        $memory = if ($module -in @('Fractional','Main','Directed')) {4096} else {2048}
        Write-Host "BUILD Steiner.$module"
        & lake env lean -j1 "-M$memory" --trust=0 -DwarningAsError=true -o ".lake/build/lib/lean/Steiner/$module.olean" "Steiner/$module.lean"
        if ($LASTEXITCODE -ne 0) { throw "Failed: Steiner.$module" }
    }
    foreach ($file in @('Steiner.lean','Controls.lean','Audit.lean')) {
        Write-Host "CHECK $file"
        & lake env lean -j1 -M4096 --trust=0 -DwarningAsError=true $file
        if ($LASTEXITCODE -ne 0) { throw "Failed: $file" }
    }
    Write-Host 'PASS: all modules, controls and axiom declarations'
} finally {
    Pop-Location
}
