# Checking the Lean proof

Run the commands from the repository root with Python 3.10 or later. A fresh
checkout needs network access to download Lean and mathlib. The
[dependency guide](DEPENDENCIES.md) lists the pinned versions. Keep the
committed `lake-manifest.json` to reproduce the build.

## Linux or macOS

Install [elan](https://github.com/leanprover/elan#installation) and put its
executables on `PATH`. Install the toolchain specified by the repository,
download the mathlib cache, and run the checker.

```sh
elan toolchain install "$(tr -d '\r\n' < lean-toolchain)"
MATHLIB_NO_CACHE_ON_UPDATE=1 lake --no-cache exe cache get --cache-from=legacy Mathlib
python3 scripts/check-proof.py
```

The imported representation-theory modules use the full `Mathlib` import, so
the cache command requests all of mathlib. The `--no-cache` option turns off
Lake's separate package artifact downloads.

## Windows

With PowerShell, Git, `curl.exe`, and `tar.exe` available, run the setup script.
It downloads the pinned Lean distribution, verifies the archive against
[`toolchain-windows.json`](../toolchain-windows.json), fetches the mathlib
cache, and builds the project.

```powershell
.\setup.ps1
python scripts/check-proof.py --lake-wrapper ./lake-local.ps1
```

If you use elan on Windows, the checker can also run as
`python scripts/check-proof.py` with `lake` on `PATH`.

## Verification

[`check-proof.py`](../scripts/check-proof.py) performs the following checks.

1. The [import check](../scripts/audit-layers.py) follows the imports of
   `QuantumOracle.Statement.Soundness`. It checks that the specification and
   its model can be built independently of the soundness proof and its
   representation-theory dependencies.
2. Lake builds the statement on its own, then the full project.
3. The [axiom audit](../AxiomAudit.lean) reports the axioms used by each listed
   declaration. The checker requires a report for every entry and permits
   only `propext`, `Classical.choice`, and `Quot.sound`.
4. Lean checks the [specification](../review/Statement.lean) and the
   [assignment of the proved theorem to that specification](../review/VerifyStatement.lean).
5. The [source audit](../scripts/audit-source-closure.py) checks that local
   imports resolve, scans the project's imported sources for proof placeholders
   and proof-checking bypasses, and verifies the hashes of the preserved Etingof
   sources.

The checker exits with status zero when all stages pass.
`logs/proof-check.json` records the input hashes, declaration counts, and
stage results. The individual logs are under `logs/proof-check-*.log`. The
two import reports are `logs/layer-audit.json` and
`logs/import-closure-audit.json`. The repository's `.gitattributes`
preserves the bytes used by the source and review manifests across checkouts.

## Continuous integration

The [GitHub Actions workflow](../.github/workflows/lean.yml) runs the same
checker on Ubuntu 24.04 for pushes, pull requests, and manual runs. Its
output includes the JSON summary. It pins the checkout action and verifies
the SHA-256 hash of the elan release archive.
