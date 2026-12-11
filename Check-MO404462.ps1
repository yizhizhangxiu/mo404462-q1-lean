param(
    [string]$Packages = (Join-Path (Split-Path -Parent $PSScriptRoot) 'formal-conjectures/.lake/packages'),
    [switch]$ReuseOriginal,
    [switch]$WithFLTContinuation,
    [string]$FLTObjects,
    [switch]$WithFLTGlobal,
    [string]$OfficialStatement,
    [string]$ObjectDirectory = (Join-Path $PSScriptRoot '.olean-4.33')
)

$ErrorActionPreference = 'Stop'
if ($OfficialStatement) {
    $officialPath = (Resolve-Path -LiteralPath $OfficialStatement).Path
    $statementBlob = git hash-object --no-filters -- $officialPath
    if ($LASTEXITCODE -or $statementBlob -ne '30611d52d71298af0f0e9b91f8a57d5a5ccd3c6a') {
        throw "The supplied statement differs from the audited Git blob. Recheck its contents."
    }
    $WithFLTGlobal = $true
    $ReuseOriginal = $false
    if (-not $PSBoundParameters.ContainsKey('ObjectDirectory')) {
        $ObjectDirectory = Join-Path $PSScriptRoot '.olean-4.33-official'
    }
}
if ($WithFLTGlobal) {
    if (-not $FLTObjects) { throw '-WithFLTGlobal requires the directory of the compiled FLT Tate and reciprocity proofs in -FLTObjects.' }
    $WithFLTContinuation = $true
}
$packagesPath = (Resolve-Path -LiteralPath $Packages).Path
[void](New-Item -ItemType Directory -Path $ObjectDirectory -Force)
$objPath = (Resolve-Path -LiteralPath $ObjectDirectory).Path

$oldLeanPath = $env:LEAN_PATH
$env:LEAN_PATH = (@($objPath) + @(Get-ChildItem -LiteralPath $packagesPath -Directory |
    ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' })) -join [IO.Path]::PathSeparator

$originals = @('MO404462Final', 'MO404462Target')
$modules = @('MO404462IdealSeries', 'MO404462Jet', 'MO404462Completion', 'MO404462Bridge',
    'MO404462Arch', 'MO404462Mellin', 'MO404462NormalSeries', 'MO404462Audit',
    'MO404462PolynomialCertificate', 'MO404462Inclusions', 'MO404462Subfields', 'MO404462Field',
    'MO404462QuarticCertificate', 'MO404462SexticCertificate', 'MO404462QuarticExtension',
    'MO404462QuarticReal', 'MO404462DiscriminantDivisibility', 'MO404462ResultantCertificate',
    'MO404462FiniteSplitting', 'MO404462OcticGenerators', 'MO404462PolynomialDiscriminants',
    'MO404462PowerBasisDiscriminant', 'MO404462TensorDiscriminant', 'MO404462RootTensor',
    'MO404462MonicOrders', 'MO404462ResidueProduct', 'MO404462OrderReduction', 'MO404462DoubleOrders',
    'MO404462SplitResidue', 'MO404462TargetSplitting', 'MO404462TargetDiscriminant',
    'MO404462QuarticDiscriminant', 'MO404462QuarticFrobenius', 'MO404462QuarticProduct', 'MO404462QuarticArchimedean',
    'MO404462FiniteDifferent', 'MO404462QuarticIdele',
    'MO404462TowerEuler', 'MO404462QuadraticTower', 'MO404462QuadraticFrobenius',
    'MO404462QuarticLocalEuler', 'MO404462QuarticTowerEuler')
if ($ReuseOriginal) {
    foreach ($module in $originals) {
        $object = Get-Item -LiteralPath (Join-Path $objPath "$module.olean")
        $source = Get-Item -LiteralPath (Join-Path $PSScriptRoot "$module.lean")
        if ($object.LastWriteTimeUtc -lt $source.LastWriteTimeUtc) {
            throw "$module.lean changed. Run without -ReuseOriginal."
        }
        Write-Output "Reusing verified $module.olean"
    }
} else {
    $modules = $originals + $modules
}
Push-Location -LiteralPath $PSScriptRoot
try {
    lean +leanprover/lean4:v4.33.1 --version
    if ($LASTEXITCODE) { throw 'Could not run Lean 4.33.1.' }
    Push-Location -LiteralPath (Join-Path $PSScriptRoot 'vendor/lean433')
    try {
        lean +leanprover/lean4:v4.33.1 '-j1' -DwarningAsError=true -o (Join-Path $objPath 'MO404462IdeleAPI.olean') MO404462IdeleAPI.lean
        if ($LASTEXITCODE) { throw 'Lean failed on the 4.33 idèle definitions.' }
    } finally { Pop-Location }
    foreach ($module in $modules) {
        Write-Output "Checking $module.lean"
        if ($OfficialStatement -and $module -eq 'MO404462Target') {
            $stage = Join-Path $objPath 'official-source'
            $statementModule = 'OMAStatements/S_mo_404462'
            foreach ($dir in @($stage, $objPath)) {
                [void](New-Item -ItemType Directory -Force -Path (Join-Path $dir 'OMAStatements'))
            }
            Copy-Item -LiteralPath $officialPath -Destination (Join-Path $stage "$statementModule.lean") -Force
            @('import OMAStatements.S_mo_404462', '',
                'namespace OMA.S_mo_404462', 'def target : Prop := type_of% @main',
                'end OMA.S_mo_404462') | Set-Content -Encoding utf8 -LiteralPath (Join-Path $stage "$module.lean")
            Push-Location -LiteralPath $stage
            try {
                lean +leanprover/lean4:v4.33.1 '-j1' -o (Join-Path $objPath "$statementModule.olean") "$statementModule.lean"
                if ($LASTEXITCODE) { throw 'Lean failed on the original statement.' }
                lean +leanprover/lean4:v4.33.1 '-j1' -DwarningAsError=true -o (Join-Path $objPath "$module.olean") "$module.lean"
                if ($LASTEXITCODE) { throw 'Lean failed on the original target type.' }
            } finally { Pop-Location }
            continue
        }
        lean +leanprover/lean4:v4.33.1 '-j1' -DwarningAsError=true -o (Join-Path $objPath "$module.olean") "$module.lean"
        if ($LASTEXITCODE) { throw "Lean failed on $module.lean." }
    }
    if ($WithFLTContinuation) {
        Push-Location -LiteralPath (Join-Path $PSScriptRoot 'vendor/fermats-last-theorem')
        try {
            foreach ($module in @('P2M/Util',
                'P2M/Sol/S_NumberField_exists_completedDedekindZeta_package',
                'Theorems/Thm_NumberField_exists_completedDedekindZeta_package',
                'P2M/Sol/S_NumberField_exists_hadamard_logDeriv_expansion_of_completedZeta_package',
                'Theorems/Thm_NumberField_exists_hadamard_logDeriv_expansion_of_completedZeta_package',
                'P2M/Sol/S_Complex_hasSum_one_div_add_one_sub_one_div_add_eq_digamma_add_eulerMascheroniConstant',
                'Theorems/Thm_Complex_hasSum_one_div_add_one_sub_one_div_add_eq_digamma_add_eulerMascheroniConstant')) {
                $object = Join-Path $objPath "$module.olean"
                [void](New-Item -ItemType Directory -Force (Split-Path -Parent $object))
                lean +leanprover/lean4:v4.33.1 '-j1' '-DmaxHeartbeats=4000000' `
                    '-DsynthInstance.maxHeartbeats=400000' '-Dbackward.isDefEq.respectTransparency.types=false' `
                    -o $object "$module.lean"
                if ($LASTEXITCODE) { throw "Lean failed on $module.lean." }
            }
        } finally { Pop-Location }
        foreach ($module in @('MO404462FLTContinuation', 'MO404462FLTHadamard',
            'MO404462FLTArtinFactor', 'MO404462FLTHadamardJet', 'MO404462FLTEulerJet',
            'MO404462FLTGamma', 'MO404462FLTUpper', 'MO404462FLTContinuationAudit')) {
            lean +leanprover/lean4:v4.33.1 '-j1' -DwarningAsError=true -o (Join-Path $objPath "$module.olean") "$module.lean"
            if ($LASTEXITCODE) { throw "Lean failed on $module.lean." }
        }
    }
    if ($FLTObjects) {
        $fltObjectPath = (Resolve-Path -LiteralPath $FLTObjects).Path
        if (-not (Test-Path -LiteralPath (Join-Path $fltObjectPath 'Definitions/Def_LanglandsTunnell_HeckeTate.olean'))) {
            throw "Missing the native HeckeTate object in $fltObjectPath."
        }
        $env:LEAN_PATH = $fltObjectPath + [IO.Path]::PathSeparator + $env:LEAN_PATH
        foreach ($module in @('MO404462ArtinReciprocity', 'MO404462FLTQuarticData',
            'MO404462FLTQuarticRoot', 'MO404462FLTHeckeCenter', 'MO404462FLTQuarticDataAudit')) {
            lean +leanprover/lean4:v4.33.1 '-j1' -DwarningAsError=true -o (Join-Path $objPath "$module.olean") "$module.lean"
            if ($LASTEXITCODE) { throw "Lean failed on $module.lean." }
        }
        if ($WithFLTContinuation) {
            $remaining = @('MO404462FLTArtinCenter', 'MO404462FLTPinnedTarget', 'MO404462FLTBoundsAudit')
            if ($WithFLTGlobal) { $remaining += @('MO404462FLTTate', 'MO404462UnramifiedSign', 'MO404462UnramifiedQ1',
                'MO404462FLTHecke', 'MO404462FLTQ1') }
            foreach ($module in $remaining) {
                lean +leanprover/lean4:v4.33.1 '-j1' -DwarningAsError=true -o (Join-Path $objPath "$module.olean") "$module.lean"
                if ($LASTEXITCODE) { throw "Lean failed on $module.lean." }
            }
        }
    }
    if ($OfficialStatement) {
        $wrapper = 'MO404462OfficialSolution'
        @('import OMAStatements.S_mo_404462', 'import MO404462FLTQ1', '',
            'theorem OMA.solution : type_of% @OMA.S_mo_404462.main := MO404462Q1.q1_native', '',
            '#print axioms OMA.solution') | Set-Content -Encoding utf8 -LiteralPath (Join-Path $stage "$wrapper.lean")
        Push-Location -LiteralPath $stage
        try {
            $audit = lean +leanprover/lean4:v4.33.1 '-j1' -DwarningAsError=true -o (Join-Path $objPath "$wrapper.olean") "$wrapper.lean"
            $result = $LASTEXITCODE
            $audit
            if ($result -or ($audit -join ' ') -notmatch "'OMA\.solution' depends on axioms: \[propext,\s*Classical\.choice,\s*Quot\.sound\]") {
                throw 'The official solution failed its proof or axiom audit.'
            }
        } finally { Pop-Location }
    }
} finally {
    Pop-Location
    $env:LEAN_PATH = $oldLeanPath
}
