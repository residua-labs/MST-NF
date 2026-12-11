# Evidence

Raw results behind the README. The files record the scope of each run. Nothing here is edited by hand; each file is the output of the command in the README's *Reproduce* section or of the tool named below.

| File | Produced by |
|---|---|
| `build.txt` | `lake build` (raw exit, job list) |
| `axiom_audit.txt` | `lake env lean scripts/AxiomAudit.lean` |
| `layer_check.txt` | standalone compilation and audit of the layers 1 and 2 publication |
| `rcc/instance_axiom_audit.txt` | `scripts/LayersAudit.lean` and `rcc-replay/InstanceAxiomAudit.lean` |
| `rcc/instance_intent_closure.txt` | RCC replay of the 5, 13 and 7 mandatory clauses across the three layers |
| `intent_axioms.txt` | `lake env lean scripts/PrintAxioms.lean` |
| `claims_check.txt` | `CLAIMS=evidence/CLAIMS.json lake env lean scripts/ClaimsCheck.lean` |
| `CLAIMS.json` | registered claims C01–C61, with theorem names, modules, statement hashes and axioms; English and Chinese statements share claim ids |
| `kernel_replay_per_module.txt`, `kernel_replay_fresh.txt` | `lean4checker` |
| `nanoda/` | export and independent kernel check, with its negative control |
| `rcc/` | the RCC executable over the intent obligation graph (`intents_*`) and over the claims graph (`claims_*`, with a tampered negative control) |
| `audit/` | independent review of the claims against their theorems |
| `native_decide.txt` | the list of `native_decide` theorems in scope (empty) |

The current build, axiom audit, claims check and the two instance receipts
were produced from the same clean source commit, `6522ef11e7978c828d2462d87532c1e209be6913`.
The release carries the same Lean source, package pins and claims registry.

## Replay the layer obligations

The RCC modules match upstream `463031b4e885ace84978d3e8bbeda08ae11f45c1`. Their file digests are in the repository manifest.

```sh
lake build
lake env bash <<'REPLAY'
set -euo pipefail
objects=$(mktemp -d)
trap 'rm -rf -- "$objects"' EXIT
mkdir -p "$objects/RCC"
export LEAN_PATH="$objects:$LEAN_PATH"
for module in RCC/GoalAdequacy RCC/FacetSnapshot RCC/EvidenceReplayability \
  RCC/SupportClosure RCC/IntentSnapshotBinding LayerIntentClosure \
  InstanceIntentClosure InstanceConformanceControl; do
  lean --root=rcc-replay -o "$objects/$module.olean" "rcc-replay/$module.lean"
done
lean --root=rcc-replay rcc-replay/InstanceClosureCheck.lean
lean scripts/LayersAudit.lean
lean --root=rcc-replay rcc-replay/InstanceAxiomAudit.lean
REPLAY
```

## Redacted copies

These three files are redacted copies: a local directory path was replaced by a neutral placeholder (`<publish-dir>`, `the publication tree`). Nothing else was changed. sha256 of each original:

| file | sha256 of original |
|---|---|
| `evidence/nanoda/nanoda_config.json` | `706121f09ccbe35adbf460072f09014dca84c205dd7554cff81856d328c3fd8c` |
| `evidence/audit/REFEREE_DELTA_round2.md` | `9918da658d4f9b3d97c49751ccc5bd55f6e705f0996310f6e1df611828453635` |
| `evidence/audit/REFEREE_DELTA_round1_40_overclaims.md` | `c0b87e3e606442731a67915f8c5def6b245d24bc5999eb6c0d31631d9077ed0c` |
