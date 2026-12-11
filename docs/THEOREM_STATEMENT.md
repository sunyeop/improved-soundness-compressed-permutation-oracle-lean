# Reading the soundness theorem

[`QuantumOracle.soundness`](../QuantumOracle/Soundness.lean) proves the
proposition [`SoundnessStatement`](../QuantumOracle/Statement/Soundness.lean).
It corresponds to the theorem “Improved soundness” in the manuscript.
This guide relates its assumptions and three conclusions to the Lean definitions.

## Oracles and algorithms

The permutation acts on $N>0$ points. The two oracles use the same
[injective encoding](../QuantumOracle/Model/Database.lean) of these points as
$w$-bit answers. The [algorithm](../QuantumOracle/Model/ConcreteAlgorithm.lean)
starts with a normalized workspace state and interleaves unitary workspace
operations with queries. Its schedule specifies ordinary or marked queries.
Within a query, the enable bit, the forward or inverse direction, and the
input point are [coherent controls](../QuantumOracle/Model/ExactCoherentQuery.lean).
The marker has its own bit in addition to the $w$ answer bits.

The formalization uses the manuscript's finite, purified query model. The
workspace includes private memory, and its initial state is independent of
the [uniform permutation register](../QuantumOracle/Model/ExactExecution.lean).
At the end, the algorithm designates an [output factor](../QuantumOracle/Model/OutputExperiment.lean).
Tracing out the rest of the workspace and the hidden oracle register gives
the output state. The theorem compares these output states for the same
algorithm making at most $q$ queries, where $4q\le N$.

## The distance and its witness

For a fixed algorithm, [`purificationDistance`](../QuantumOracle/Model/PurificationDistance.lean)
is the infimum of the vector distances between normalized purifications of
its two output states on a common finite ancilla. The ancilla dimension can
vary. [`OutputExperiment.Dist encode q`](../QuantumOracle/Model/OutputExperiment.lean)
is the supremum of this distance over algorithms making at most $q$ queries,
including their choices of output factor.

The proof [constructs a pair of purifications](../QuantumOracle/Model/SoundnessPurification.lean).
It applies the isometry $W_N$ to the hidden permutation register in the
random-permutation experiment, so the resulting vector and the compressed
experiment's final vector lie in the same space. The common ancilla consists
of the database register and the discarded workspace. Lean calls this pair
`p := outputPurification encode a`. The type of `p` records the normalization
and the two reduced-state identities.

## The three conclusions

| In the Lean statement | Meaning |
| --- | --- |
| [`p.distance ≤ 4 * (q : ℝ) / Real.sqrt (N : ℝ)`](../QuantumOracle/Proof/FiniteSoundnessWitness.lean) | The constructed purifications are at Euclidean distance at most $4q/\sqrt N$. |
| [`OutputExperiment.Dist encode q ≤ 4 * (q : ℝ) / Real.sqrt (N : ℝ)`](../QuantumOracle/Proof/FiniteSoundness.lean) | The same bound holds for the supremum over algorithms. |
| [The inequality for every output subspace `P`](../QuantumOracle/Proof/ImprovedSoundness.lean) | The absolute difference between the norms of the two projected vectors is at most $\mathsf{Dist}(q)$. |

In the last conclusion, [`project P`](../QuantumOracle/Model/ProjectorPurification.lean)
acts by orthogonal projection on the output and by the identity on the ancilla.
Its norm on each final vector is the square root of that projection's success
probability. This norm depends only on the output state, so its difference
between experiments can be bounded using the infimum over common purifications.

The [proof guide](PROOF_MAP.md) follows the argument behind the three inequalities.
The [statement review](../review/README.md) collects their Lean definitions.
