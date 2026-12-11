# Dependencies and source provenance

[Lean 4.32.2](../lean-toolchain) and the [Lake manifest](../lake-manifest.json)
fix the toolchain and package versions. The [package configuration](../lakefile.toml)
has two direct dependencies, mathlib and a local copy of the Etingof
representation-theory formalization. The project also compiles an adaptation
of the ProofAtlas hook-length proof.

## Package revisions

| Package | Source | Revision |
| --- | --- | --- |
| mathlib | Git | `905b95818eb32af7874a58b427f50c1711a5e96c` |
| RepresentationTheoryFormalization | Local copy of `clean-code/release` | `9587adb8833ebd14d6f3c586a39fac0241c9df63` |
| plausible | Via mathlib | `e12c1910fe855cbfc38803cd4e55543906d5fa62` |
| LeanSearchClient | Via mathlib | `c5d5b8fe6e5158def25cd28eb94e4141ad97c843` |
| importGraph | Via mathlib | `7e9612bf0b9ee66db3cb5b9988a35afc706f5a12` |
| proofwidgets | Via mathlib | `6e311e2a844da9b2cc3971187df2fe0066947b93` |
| aesop | Via mathlib | `a7dbf0c63b694e47f425f3dcddbc0e178bb432d3` |
| Qq | Via mathlib | `38d591e778f100aec9762bb582f9c7f55f50e9dc` |
| batteries | Via mathlib | `023ce7d62a0531e22a5331e20b587817a80d49ff` |
| Cli | Transitive Git dependency | `88679d088c9720c27ebdf2ba4dafe17341747f94` |

The Etingof package uses the same Lean and mathlib versions as the parent
project. Its Lake package is called `RepresentationTheoryFormalization`, and
its Lean modules use the prefix `RepresentationTheory`.

## Specht modules

The [Etingof representation-theory formalization](https://github.com/mathlib-initiative/Etingof-RepresentationTheory-draft1/tree/9587adb8833ebd14d6f3c586a39fac0241c9df63/clean-code/release)
provides results about Specht modules, their dimensions, and their restrictions.
The project uses them to determine the [Gram eigenvalues](../QuantumOracle/Proof/SpechtSpectralFormula.lean)
that normalize the permutation-state embedding. All 835 files from the
upstream release subtree are preserved. The [source manifest](../vendor/etingof-representation-theory/_provenance/source-manifest.json)
records their paths and SHA-256 hashes.

## Hook-length formula

The [ProofAtlas formalization](https://www.proofatlas.ai/formalizations/hook-length-formula/)
proves the hook-length formula and a recurrence for standard tableaux. Its
original [`Basic.lean`](../vendor/proofatlas/hook-length-formula/Basic.lean)
comes from commit `7e628b6361f20e33d6b8214adc608685b9d4da2d` and has SHA-256
`bfcd609759bb37494f274922f11b212beaae2dce56da4e197912ced7915089a6`.
The upstream verification used Lean 4.29.1.

For Lean 4.32.2, the project compiles
[`HookLengthFormula.lean`](../QuantumOracle/Proof/HookLengthFormula.lean) with a
[compatibility lemma](../QuantumOracle/Proof/HookLengthCompat.lean) about a
Lagrange coefficient. [`SpechtHookBridge.lean`](../QuantumOracle/Proof/SpechtHookBridge.lean)
relates the tableau counts and hook products used by the two formalizations.

## Verification and licenses

The [proof checker](REPRODUCIBILITY.md) records the imported modules and
verifies the hashes of the preserved Etingof sources. The
[source exporter](PUBLISHING.md) also checks the hash of the original
ProofAtlas file. The [third-party notices](../THIRD_PARTY_NOTICES.md) record
attribution and licenses for the upstream and adapted sources.
