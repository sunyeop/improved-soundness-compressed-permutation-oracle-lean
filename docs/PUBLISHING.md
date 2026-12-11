# Exporting the source

The exporter collects the Lean sources, pinned dependency versions, vendored
proofs and licenses, documentation, and verification scripts. Its file list
excludes build artifacts and caches.

From the repository root, check the proof and regenerate the definition
excerpts before creating a source snapshot.

```sh
python scripts/check-proof.py
lake --no-cache lean review/tools/ExtractDependencies.lean
python review/tools/build-review.py
python scripts/export-source.py
```

With the local Windows toolchain, run
`python scripts/check-proof.py --lake-wrapper ./lake-local.ps1` and use
`.\lake-local.ps1` in place of `lake --no-cache` for the extraction command.

The exporter writes `release/quantum-oracle-lean/` and
`release/quantum-oracle-lean.zip`. If either path already exists, choose
a new snapshot name with `--name`. The exported `SOURCE_MANIFEST.json`
records each file's size and SHA-256 hash. See the
[build instructions](REPRODUCIBILITY.md) to check an exported copy and the
[third-party notices](../THIRD_PARTY_NOTICES.md) for the licenses of vendored code.
