# A guide to the soundness proof

The proof compares the same algorithm in the random-permutation and compressed
experiments. The first difficulty is that the hidden registers have different
bases. After embedding the permutation register in the database register, the
proof compares the two queries on states reachable in the random-permutation
experiment. The [theorem guide](THEOREM_STATEMENT.md) gives the final statement.

## From permutation states to database states

A [database](../QuantumOracle/Model/Database.lean) is a partial injection.
For each database, take the [uniform superposition](../QuantumOracle/Model/ConsistentState.lean)
of permutations extending it. The span of these vectors for databases of size
$t$ is the [subspace $K_{N,t}$](../QuantumOracle/Model/KnowledgeSpace.lean).
Layer $0$ is $K_{N,0}$. For $1\le t\le N$,
[layer $t$](../QuantumOracle/Model/HarmonicLayers.lean) is the orthogonal
complement of $K_{N,t-1}$ in $K_{N,t}$.

On layer $t$, the [encoding](../QuantumOracle/Model/RawEmbedding.lean) takes
overlaps with the vectors for databases of size $t$. Distinct databases may
have a common extension, so their vectors need not be orthogonal. The
[polar decomposition](../QuantumOracle/Model/PolarEmbedding.lean) normalizes
the encoding. The resulting isometry $W_N$ (`PolarEmbedding.candidate` in Lean)
sends the uniform permutation state to the empty database.

## Fixing the answer to a query

Fix a forward query at $x$. The [conditioning map](../QuantumOracle/Proof/Conditioning.lean)
groups permutations by their answer $y$ at $x$, encodes the remaining bijection
on $N-1$ points, and inserts $(x,y)$ into the database. This gives a state to
compare with the one obtained by embedding the original permutation state and
[decompressing at $x$](../QuantumOracle/Model/Compression.lean).

The normalization on each irreducible component is determined by a
[Gram eigenvalue](../QuantumOracle/Proof/SpechtSpectralFormula.lean).
Fixing the answer restricts the possible components on $N-1$ points to
[partitions obtained by deleting a corner](../QuantumOracle/Proof/ResidualBranchSupport.lean)
from the original partition. For each such pair the
[hook-length calculation](../QuantumOracle/Proof/ConditioningSpechtBounds.lean)
bounds the distance between the two states. The
[orthogonality of the error vectors](../QuantumOracle/Proof/ConditioningCrossTerms.lean)
allows the component bounds to be combined. The resulting
[bound on the conditioning error](../QuantumOracle/Proof/FiniteSoundness.lean)
is $2/\sqrt N$ on unit vectors in $K_{N,t}$ for $4t\le N$ and $N>0$.

## One query and the final states

The [query comparison](../QuantumOracle/Proof/ConditioningComparison.lean)
uses the conditioning bound before and after the answer is written, giving
$4/\sqrt N$ per query. The proof treats
[inverse queries](../QuantumOracle/Proof/ConditioningInverseComparison.lean)
by inversion and [coherent controls](../QuantumOracle/Proof/CoherentComparison.lean)
by summing squared norms over orthogonal control states. A query increases
the [reachable level](../QuantumOracle/Model/ExactQueryGrowth.lean) by at most one.
For $4q\le N$, the bound therefore applies at every step of a $q$-query run.

The [hybrid argument](../QuantumOracle/Proof/ConcreteHybrid.lean) sums the
per-query errors. The [common purifications](../QuantumOracle/Proof/FiniteSoundnessWitness.lean)
retain the hidden database and the discarded workspace as their shared
ancilla. Their distance is at most $4q/\sqrt N$. Taking the infimum over
purifications and the supremum over algorithms gives the
[output distance bound](../QuantumOracle/Proof/FiniteSoundness.lean). The
[final theorem](../QuantumOracle/Proof/ImprovedSoundness.lean) also bounds the
difference of projected norms for any final output projection.
