param(
    [ValidateSet('A','B','Cost','BStability','ACores','Graphs','Both','All')][string]$Paper = 'All',
    [string]$Packages,
    [string[]]$ExtraLibraries = @(),
    [string]$Lean = 'lean'
)
# Run in the unpacked project. An existing Mathlib cache is optional.
$ErrorActionPreference = 'Stop'
[Console]::OutputEncoding = [System.Text.UTF8Encoding]::new($false)
$previous = $env:LEAN_PATH
Push-Location -LiteralPath $PSScriptRoot
try {
    if ($Packages) {
        $paths = @(Get-ChildItem -LiteralPath $Packages -Directory |
            ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } |
            Where-Object { Test-Path -LiteralPath $_ -PathType Container })
        foreach ($lib in $ExtraLibraries) {
            if (-not (Test-Path -LiteralPath $lib -PathType Container)) {
                throw "Lean library directory not found $lib"
            }
            $paths += (Resolve-Path -LiteralPath $lib).Path
        }
        if ($paths.Count -eq 0) { throw 'No built Lean packages found.' }
        $env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
    }
    $papers = if ($Paper -eq 'All') { 'A','B','Cost','BStability','ACores','Graphs' } elseif ($Paper -eq 'Both') { 'A','B' } else { $Paper }
    $requires = @{ BStability = 'B'; ACores = 'A' }
    $bases = @($papers | ForEach-Object { $requires[$_] } | Where-Object { $_ } | Sort-Object -Unique)
    $prepared = @{}
    if ($bases.Count -gt 0) {
        if ($Packages) {
            $build = Join-Path $PSScriptRoot '.lake/verification'
            New-Item -Path $build -ItemType Directory -Force | Out-Null
            $env:LEAN_PATH = (@($build) + $paths) -join [IO.Path]::PathSeparator
        } else {
            $targets = @($bases | ForEach-Object { "Paper37$_" })
            & lake build @targets
            if ($LASTEXITCODE -ne 0) { throw 'Building project dependencies failed.' }
        }
    }
    foreach ($which in $papers) {
        $file = "Paper37$which.lean"
        $source = Get-Content -LiteralPath $file -Encoding UTF8 -Raw
        if ($source -match '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b') {
            throw "Unexpected proof escape in $file"
        }
        $checks = [regex]::Matches($source,'(?m)^#print axioms (\S+)')
        $decls = [regex]::Matches($source,'(?m)^(?:@\[[^\]\r\n]+\]\s+)*(?:private )?(?:theorem|lemma)\s+(\S+)')
        $expected = $checks.Count
        $checkedNames = @($checks | ForEach-Object { $_.Groups[1].Value })
        $declaredNames = @($decls | ForEach-Object { ($_.Groups[1].Value -split '\.')[-1] } | Sort-Object -CaseSensitive)
        $reportedNames = @($checkedNames | ForEach-Object { ($_ -split '\.')[-1] } | Sort-Object -CaseSensitive)
        $distinctNames = @($checkedNames | Sort-Object -CaseSensitive -Unique)
        if ($decls.Count -ne $expected -or $distinctNames.Count -ne $expected -or
                ($declaredNames -join '|') -cne ($reportedNames -join '|')) {
            throw "Proof declarations and dependency requests do not match for $file"
        }
        if ($expected -eq 0) { throw 'The dependency report is missing.' }
        Write-Host "Checking $file"
        if ($Packages) {
            $dependency = $requires[$which]
            if ($dependency -and -not $prepared[$dependency]) {
                $depName = "Paper37$dependency"
                & $Lean -j 1 -DwarningAsError=true -o (Join-Path $build "$depName.olean") "$depName.lean" | Out-Null
                if ($LASTEXITCODE -ne 0) { throw "Building $depName failed." }
                $prepared[$dependency] = $true
            }
            if ($which -in $bases) {
                $lines = @(& $Lean -j 1 -DwarningAsError=true -o (Join-Path $build "Paper37$which.olean") $file)
                $prepared[$which] = $LASTEXITCODE -eq 0
            } else {
                $lines = @(& $Lean -j 1 -DwarningAsError=true $file)
            }
        } else {
            $lines = @(& lake env lean -j 1 -DwarningAsError=true $file)
        }
        $status = $LASTEXITCODE
        $lines | ForEach-Object { Write-Output $_ }
        if ($status -ne 0) { throw "Lean exited with code $status" }
        $count = 0
        foreach ($line in $lines) {
            if ($line -match "^'([^']+)' (does not depend on any axioms|depends on axioms:)") {
                $actual = $Matches[1]
                if ($count -ge $expected -or
                    ($actual -cne $checkedNames[$count] -and
                    -not $actual.EndsWith('.' + $checkedNames[$count], [StringComparison]::Ordinal))) {
                    throw "Unexpected report for $actual"
                }
            }
            if ($line -match 'does not depend on any axioms$') { $count++ }
            elseif ($line -match 'depends on axioms: \[(.*)\]$') {
                $count++
                foreach ($name in ($Matches[1] -split ', ')) {
                    if ($name -cnotin 'propext','Classical.choice','Quot.sound') {
                        throw "Unexpected dependency $name"
                    }
                }
            }
        }
        if ($count -ne $expected) { throw "Expected $expected reports and found $count" }
        Write-Host "PASS $file ($count dependency reports)"
    }
} finally {
    $env:LEAN_PATH = $previous
    Pop-Location
}
