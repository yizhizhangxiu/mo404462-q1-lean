param(
    [Parameter(Mandatory)][string]$FLTObjects,
    [string]$OfficialObjects = (Join-Path $PSScriptRoot '.olean-4.33-official'),
    [string]$Packages = (Join-Path (Split-Path -Parent $PSScriptRoot) 'formal-conjectures/.lake/packages'),
    [string]$OutputDirectory = (Join-Path $PSScriptRoot '.olean-q1parts'),
    [ValidateSet('Arithmetic','Continuation','OrderBound','Reciprocity','SignedEquation','Factorization','Assemble')]
    [string]$Part = 'Assemble'
)
$ErrorActionPreference = 'Stop'
$official = (Resolve-Path -LiteralPath $OfficialObjects).Path
if (-not (Test-Path -LiteralPath (Join-Path $official 'OMAStatements/S_mo_404462.olean'))) {
    throw 'First compile the project with Check-MO404462.ps1 -OfficialStatement.'
}
$flt = (Resolve-Path -LiteralPath $FLTObjects).Path
$libs = Get-ChildItem -LiteralPath $Packages -Directory | ForEach-Object {
    Join-Path $_.FullName '.lake/build/lib/lean'
}
$deps = @{
    Arithmetic = @(); Continuation = @(); OrderBound = @('Arithmetic')
    Reciprocity = @(); SignedEquation = @('Reciprocity')
    Factorization = @('Arithmetic','SignedEquation')
    Assemble = @('Continuation','OrderBound','Factorization')
}
$audited = @{
    Arithmetic = @('Q1Parts.irreducible','Q1Parts.arithmetic')
    Continuation = @('Q1Parts.continuation'); OrderBound = @('Q1Parts.orderBound')
    Reciprocity = @('Q1Parts.admissible'); SignedEquation = @('Q1Parts.signedCompletion')
    Factorization = @('Q1Parts.squareFactor'); Assemble = @('Q1Parts.orderTwo','OMA.solution')
}
$checked = [Collections.Generic.HashSet[string]]::new()
[void](New-Item -ItemType Directory -Force -Path (Join-Path $OutputDirectory 'Q1Parts'))
$outDir = (Resolve-Path -LiteralPath $OutputDirectory).Path
$oldPath = $env:LEAN_PATH
$env:LEAN_PATH = (@($outDir,$flt,$official) + @($libs)) -join [IO.Path]::PathSeparator

function Build-Part([string]$name) {
    if ($checked.Contains($name)) { return }
    foreach ($dep in $deps[$name]) { Build-Part $dep }
    $source = "Q1Parts/$name.lean"
    Write-Output "Checking $source"
    lean +leanprover/lean4:v4.33.1 '-j1' -DwarningAsError=true -o (Join-Path $outDir "Q1Parts/$name.olean") $source
    if ($LASTEXITCODE) { throw "Lean failed on $source." }
    [void]$checked.Add($name)
}

Push-Location -LiteralPath $PSScriptRoot
try {
    lean +leanprover/lean4:v4.33.1 --version
    if ($LASTEXITCODE) { throw 'Lean 4.33.1 is unavailable.' }
    Build-Part $Part
    $targets = @($checked | Sort-Object | ForEach-Object { $audited[$_] })
    $auditFile = Join-Path $outDir "Audit$Part.lean"
    @("import Q1Parts.$Part") + @($targets | ForEach-Object { "#print axioms $_" }) |
        Set-Content -Encoding utf8 -LiteralPath $auditFile
    Push-Location -LiteralPath $outDir
    try {
        $audit = lean +leanprover/lean4:v4.33.1 '-j1' -DwarningAsError=true "Audit$Part.lean"
        if ($LASTEXITCODE) { throw "Could not audit $Part." }
    } finally { Pop-Location }
    $report = $audit -join "`n"
    foreach ($decl in $targets) {
        $pattern = "'" + [regex]::Escape($decl) + "' depends on axioms: \[propext,\s*Classical\.choice,\s*Quot\.sound\]"
        if ($report -notmatch $pattern) { throw "Unexpected axiom dependencies for $decl." }
    }
    $audit
    if ($Part -eq 'Assemble') {
        lean +leanprover/lean4:v4.33.1 '-j1' -DwarningAsError=true Q1Parts/DependencyAudit.lean
        if ($LASTEXITCODE) { throw 'The dependency audit of the assembled proof failed.' }
    }
} finally {
    Pop-Location
    $env:LEAN_PATH = $oldPath
}
