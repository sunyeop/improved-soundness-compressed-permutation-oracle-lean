# Improved soundness for compressed permutation oracles

This repository formalizes the [soundness theorem for the compressed permutation
oracle](https://eprint.iacr.org/2026/2135) in Lean 4. Consider a quantum algorithm making at most $q$ queries to a
uniform random permutation on $N$ points or its inverse. If $N>0$ and $4q\le N$,
the output states of the random-permutation experiment and the compressed-oracle
experiment admit common purifications at distance at most $4q/\sqrt N$.

The theorem [`QuantumOracle.soundness`](QuantumOracle/Soundness.lean) also bounds
the difference in the square roots of the success probabilities for any final
output projection. The [theorem guide](docs/THEOREM_STATEMENT.md) relates each
conclusion to the manuscript and gives the definition of the distance.

```lean
import QuantumOracle.Soundness

#check QuantumOracle.soundness
#print axioms QuantumOracle.soundness
```

## Reading the proof

The [statement](QuantumOracle/Statement/Soundness.lean) can be read independently
of the proof. The [statement review guide](review/README.md) links its terms to
the definitions of the two experiments.

The [proof guide](docs/PROOF_MAP.md) follows the construction of the isometry
from permutation states to database states, the comparison of a query in the
two experiments, and the hybrid argument that gives the bound after $q$ queries.

## Checking the proof

With [elan](https://lean-lang.org/install/) and Python 3.10 or later, run the
following commands from the repository root.

```sh
lake --no-cache exe cache get --cache-from=legacy Mathlib
python3 scripts/check-proof.py
```

The checker builds the statement and proof, checks their agreement, and audits
the listed declarations for axiom dependencies. It permits `propext`,
`Classical.choice`, and `Quot.sound`. See the
[build instructions](docs/REPRODUCIBILITY.md) for Windows setup and verification
logs, and the [dependency guide](docs/DEPENDENCIES.md) for the versions of Lean,
mathlib, and the representation-theory and hook-length proofs.

## License

Original project code is licensed under [MIT](LICENSE). The Etingof and
ProofAtlas sources, including the adapted hook-length proof, retain their
Apache-2.0 licenses and notices. See [Third-party notices](THIRD_PARTY_NOTICES.md).
