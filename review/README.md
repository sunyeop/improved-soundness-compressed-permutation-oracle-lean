# Reviewing the Lean statement

Start with the [theorem statement](../QuantumOracle/Statement/Soundness.lean).
It quantifies over a finite query algorithm and bounds three quantities for the
random-permutation and compressed experiments. The [theorem guide](../docs/THEOREM_STATEMENT.md)
explains how these conclusions correspond to the manuscript.

To inspect the objects in the statement, read the [core definitions](CORE_DEFINITIONS.md)
in order. They follow an algorithm from its initial state and queries to its
final output and the common purifications used in the theorem. The
[definition list](DEFINITIONS.md) also gives the source of each definition,
the types of the named proofs it uses, and references to library declarations.

## Checking the statement against the proof

[`Statement.lean`](Statement.lean) imports the specification.
[`VerifyStatement.lean`](VerifyStatement.lean) imports the proof and asks Lean
to check that it proves the specified proposition. After
[setting up the project](../docs/REPRODUCIBILITY.md), run these commands from
the repository root.

```sh
lake --no-cache build QuantumOracle.Statement.Soundness
lake --no-cache lean review/Statement.lean
lake --no-cache lean review/VerifyStatement.lean
```

With the Windows toolchain installed by `setup.ps1`, use `.\lake-local.ps1`
in place of `lake --no-cache`.

## Where the excerpts come from

The [extractor](tools/README.md) follows references in the theorem's type
and in the data definitions it uses. For a named proof it records the
proposition. Inline proof terms in data definitions can introduce further
references. The [dependency graph](semantic-dependencies.json) lists those
references and the points where extraction stops at a library declaration.
The excerpts retain the namespace, variables, and instances of their source
files. The [source manifest](SOURCE_MANIFEST.json) records the files, source
ranges, and SHA-256 hashes.

The review documentation and tools use the project's [MIT license](LICENSE).
Source excerpts retain the attribution and license of their original files.
