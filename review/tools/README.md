# Extracting the definitions used in the soundness statement

From the repository root, run the following commands after
[setting up the Lean toolchain](../../docs/REPRODUCIBILITY.md).

```sh
lake --no-cache lean review/tools/ExtractDependencies.lean
python review/tools/build-review.py
```

On Windows with the project toolchain, use `.\lake-local.ps1` in place of
`lake --no-cache`. The first command writes
[`semantic-dependencies.json`](../semantic-dependencies.json). The second
uses this graph to render the [core definitions](../CORE_DEFINITIONS.md) and
the [complete list](../DEFINITIONS.md), and to produce the
[source manifest](../SOURCE_MANIFEST.json).

## Declarations in the graph

The extractor starts from the type of `QuantumOracle.ImprovedSoundness.soundness`.
[`QuantumOracle.soundness`](../../QuantumOracle/Soundness.lean) checks that this
theorem has the type in the [statement file](../../QuantumOracle/Statement/Soundness.lean).
For each project declaration, the extractor follows references in its type.
It also follows references in data definitions, inductive constructors,
recursor rules, and the structures used by kernel projections.

For a named proof, `Lean.Meta.isProp` identifies the declaration as a proof
and the traversal stops after its proposition. Inline proof terms in data
definitions may still refer to other named proofs. At declarations from
`Mathlib`, `Lean`, `Std`, or `Init`, the extractor records the name and source
module and stops. The source module determines whether to stop, regardless of
the declaration's namespace.

## Reading a source range

Each project declaration has a name, classification, type, source module, and
list of direct dependencies. When a generated declaration lacks a source
range, `sourceOwner` and `rangeInheritedFromParent` identify the parent whose
range it inherits. Line numbers start at 1. Columns count Unicode code points
from 0, and the end position is exclusive.

The renderer groups fields and other generated declarations that come from the
same source command. An excerpt can include its documentation comment and uses
the namespace and variables of the original Lean file. The graph records
references in elaborated expressions, including implicit arguments that the
printed types may omit. [`reading-order.json`](reading-order.json) selects and
orders the definitions in the shorter guide.
