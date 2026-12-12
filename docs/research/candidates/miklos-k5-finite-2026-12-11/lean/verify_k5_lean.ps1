param(
    [Parameter(Mandatory = $true)]
    [string]$LeanProjectRoot
)

$ErrorActionPreference = 'Stop'
$projectRoot = (Resolve-Path -LiteralPath $LeanProjectRoot).Path
$sourceRoot = $PSScriptRoot
$stageRoot = Join-Path $projectRoot ('.k5-lean-stage-' + [guid]::NewGuid().ToString('N'))
$stageModules = Join-Path $stageRoot 'MiklosK5'
$buildModules = Join-Path $projectRoot '.lake/build/lib/lean/MiklosK5'
$moduleNames = @(
    'GreedyRainbowMatching',
    'K5BaseShiftBounds',
    'Lemma43ColumnSum',
    'PathMatchingAvoidVertex',
    'Lemma45EdgeEdit',
    'CaterpillarSubdivision',
    'Lemma43Deletion',
    'Lemma43Counting',
    'Lemma43ReindexedDeletion',
    'Lemma45Realization',
    'Lemma45OptionRelabel'
)
$records = [System.Collections.Generic.List[object]]::new()

if (-not (Test-Path -LiteralPath (Join-Path $projectRoot 'lakefile.toml')) -and
    -not (Test-Path -LiteralPath (Join-Path $projectRoot 'lakefile.lean'))) {
    throw "No lakefile found under LeanProjectRoot: $projectRoot"
}

New-Item -ItemType Directory -Force -Path $stageModules | Out-Null
New-Item -ItemType Directory -Force -Path $buildModules | Out-Null
Push-Location -LiteralPath $projectRoot

try {
    foreach ($module in $moduleNames) {
        $fileName = "$module.lean"
        $sourcePath = Join-Path $sourceRoot $fileName
        $stagedPath = Join-Path $stageModules $fileName
        $oleanPath = Join-Path $buildModules "$module.olean"
        Copy-Item -LiteralPath $sourcePath -Destination $stagedPath

        $sourceHash = (Get-FileHash -LiteralPath $sourcePath -Algorithm SHA256).Hash.ToLowerInvariant()
        $started = Get-Date
        $output = & lake env lean $stagedPath -o $oleanPath 2>&1
        $exitCode = $LASTEXITCODE
        $elapsed = [math]::Round(((Get-Date) - $started).TotalSeconds, 3)
        $outputText = ($output | ForEach-Object { "$_" }) -join "`n"
        $axioms = @([regex]::Matches($outputText, 'depends on axioms: \[(.*?)\]') |
            ForEach-Object { $_.Groups[1].Value -split ',\s*' } |
            Where-Object { $_ } | Select-Object -Unique)

        $records.Add([pscustomobject]@{
            file = $fileName
            source_sha256 = $sourceHash
            exit_code = $exitCode
            seconds = $elapsed
            olean = $oleanPath.Substring($projectRoot.Length).TrimStart([char[]]@('\', '/')).Replace('\', '/')
            axioms = $axioms
            output = $outputText
        })
    }
}
finally {
    if (Test-Path -LiteralPath $stageRoot) {
        Remove-Item -LiteralPath $stageRoot -Recurse -Force
    }
    Pop-Location
}

$leanVersionOutput = & lake env lean --version 2>&1
$leanVersion = ($leanVersionOutput | ForEach-Object { "$_" }) -join "`n"
$allAxioms = @($records | ForEach-Object { $_.axioms } | Select-Object -Unique)
$receipt = [pscustomobject]@{
    toolchain = $leanVersion
    project_root = $projectRoot
    invocation = 'powershell -ExecutionPolicy Bypass -File verify_k5_lean.ps1 -LeanProjectRoot <Lean project root>'
    module_order = $moduleNames
    files = $records
    axioms = $allAxioms
    sorryAx = (($records | Where-Object { $_.output -match 'sorryAx' }).Count -gt 0)
    scope = 'Compiles all eleven current dossier modules, including the Lemma 4.3 leaf/excess counting argument, backbone edits, deletion arithmetic and reindexing, degree ledgers, cross-colour edge-disjointness, the conditional Option (Fin n) realization constructor from an explicit Lemma45EditWitness, and its relabelling back to Fin (n+1) (Lemma45OptionRelabel). Constructing that edit witness from Lemmas 4.1/5.1 remains open; the full 17-to-18 lift is conditional on it.'
}
$receiptPath = Join-Path $sourceRoot 'LeanNewFiles-verification.json'
$receipt | ConvertTo-Json -Depth 8 | Set-Content -LiteralPath $receiptPath -Encoding utf8

if (@($records | Where-Object { $_.exit_code -ne 0 }).Count -gt 0) {
    throw "One or more Lean modules failed; see $receiptPath"
}

Get-Content -Raw -LiteralPath $receiptPath
