# Core definitions in the soundness statement

These excerpts follow the two oracle experiments from their query registers to the distance between their output states.
Read them alongside the [theorem statement](../QuantumOracle/Statement/Soundness.lean).
The [complete list](DEFINITIONS.md) gives the remaining definitions and the propositions used to construct them.

## States, partial traces, and common purifications

A common purification consists of two unit vectors with prescribed reduced states on the output register.

<a id="source-98"></a>
### `QuantumOracle.PureState`

[`QuantumOracle/Model/PurificationDistance.lean`, lines 18–18](../QuantumOracle/Model/PurificationDistance.lean#L18-L18) · `type`

```lean
abbrev PureState (d n : ℕ) := EuclideanSpace ℂ (Fin d × Fin n)
```

[This excerpt in the complete list](DEFINITIONS.md#source-98)

<a id="source-99"></a>
### `QuantumOracle.ReducedState`

[`QuantumOracle/Model/PurificationDistance.lean`, lines 19–19](../QuantumOracle/Model/PurificationDistance.lean#L19-L19) · `type`

```lean
abbrev ReducedState (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
```

[This excerpt in the complete list](DEFINITIONS.md#source-99)

<a id="source-100"></a>
### `QuantumOracle.reducedState`

[`QuantumOracle/Model/PurificationDistance.lean`, lines 21–23](../QuantumOracle/Model/PurificationDistance.lean#L21-L23) · `definition`

```lean
/-- Partial trace of the rank-one matrix `|ψ⟩⟨ψ|` over the common ancilla. -/
def reducedState {d n : ℕ} (ψ : PureState d n) : ReducedState d :=
  fun i j => ∑ a : Fin n, ψ (i, a) * star (ψ (j, a))
```

[This excerpt in the complete list](DEFINITIONS.md#source-100)

<a id="source-101"></a>
### `QuantumOracle.CommonPurification`

[`QuantumOracle/Model/PurificationDistance.lean`, lines 25–34](../QuantumOracle/Model/PurificationDistance.lean#L25-L34) · `type`

```lean
/-- A pair of normalized purifications of the specified reduced states on a common finite
ancilla. -/
structure CommonPurification {d : ℕ} (ρ σ : ReducedState d) where
  ancillaDim : ℕ
  exactVector : PureState d ancillaDim
  compressedVector : PureState d ancillaDim
  exact_normalized : ‖exactVector‖ = 1
  compressed_normalized : ‖compressedVector‖ = 1
  exact_reduction : reducedState exactVector = ρ
  compressed_reduction : reducedState compressedVector = σ
```

<details>
<summary>Declarations from this source command</summary>

- `QuantumOracle.CommonPurification`
- `QuantumOracle.CommonPurification.ancillaDim`
- `QuantumOracle.CommonPurification.compressedVector`
- `QuantumOracle.CommonPurification.exactVector`
- `QuantumOracle.CommonPurification.mk`

</details>

[This excerpt in the complete list](DEFINITIONS.md#source-101)

<a id="source-102"></a>
### `QuantumOracle.CommonPurification.distance`

[`QuantumOracle/Model/PurificationDistance.lean`, lines 36–38](../QuantumOracle/Model/PurificationDistance.lean#L36-L38) · `definition`

```lean
def CommonPurification.distance {d : ℕ} {ρ σ : ReducedState d}
    (p : CommonPurification ρ σ) : ℝ :=
  ‖p.exactVector - p.compressedVector‖
```

[This excerpt in the complete list](DEFINITIONS.md#source-102)

<a id="source-103"></a>
### `QuantumOracle.purificationDistance`

[`QuantumOracle/Model/PurificationDistance.lean`, lines 49–51](../QuantumOracle/Model/PurificationDistance.lean#L49-L51) · `definition`

```lean
/-- The infimum of the distances between common purifications. -/
def purificationDistance {d : ℕ} (ρ σ : ReducedState d) : ℝ :=
  sInf (Set.range (CommonPurification.distance (ρ := ρ) (σ := σ)))
```

[This excerpt in the complete list](DEFINITIONS.md#source-103)

## Permutations and databases

A database stores a partial injection on Fin N. An encoding assigns a distinct bit string to each permutation point.

<a id="source-37"></a>
### `QuantumOracle.Database`

[`QuantumOracle/Model/Database.lean`, lines 16–21](../QuantumOracle/Model/Database.lean#L16-L21) · `type`

```lean
/-- A finite graph representing a partial injective function on `Fin N`. -/
structure Database (N : ℕ) where
  edges : Finset (Fin N × Fin N)
  functional : ∀ ⦃e f⦄, e ∈ edges → f ∈ edges → e.1 = f.1 → e.2 = f.2
  injective : ∀ ⦃e f⦄, e ∈ edges → f ∈ edges → e.2 = f.2 → e.1 = f.1
  deriving DecidableEq
```

<details>
<summary>Declarations from this source command</summary>

- `QuantumOracle.Database`
- `QuantumOracle.Database.casesOn`
- `QuantumOracle.Database.edges`
- `QuantumOracle.Database.mk`
- `QuantumOracle.Database.rec`
- `QuantumOracle.instDecidableEqDatabase`
- `QuantumOracle.instDecidableEqDatabase.decEq`
- `QuantumOracle.instDecidableEqDatabase.decEq.match_1`

</details>

[This excerpt in the complete list](DEFINITIONS.md#source-37)

<a id="source-43"></a>
### `QuantumOracle.Database.lookup`

[`QuantumOracle/Model/Database.lean`, lines 81–83](../QuantumOracle/Model/Database.lean#L81-L83) · `definition`

```lean
/-- The option-valued partial function encoded by the edge graph. -/
noncomputable def lookup (I : Database N) (x : Fin N) : Option (Fin N) :=
  if h : ∃ y, (x, y) ∈ I.edges then some h.choose else none
```

[This excerpt in the complete list](DEFINITIONS.md#source-43)

<a id="source-93"></a>
### `QuantumOracle.PermutationExtensions.Perm`

[`QuantumOracle/Model/PermutationExtensions.lean`, lines 12–12](../QuantumOracle/Model/PermutationExtensions.lean#L12-L12) · `type`

```lean
abbrev Perm (N : ℕ) := Equiv.Perm (Fin N)
```

[This excerpt in the complete list](DEFINITIONS.md#source-93)

<a id="source-48"></a>
### `QuantumOracle.BasisLookup.Bits`

[`QuantumOracle/Model/Database.lean`, lines 399–400](../QuantumOracle/Model/Database.lean#L399-L400) · `type`

```lean
/-- A fixed-length bit string. -/
abbrev Bits (w : ℕ) := Fin w → Bool
```

[This excerpt in the complete list](DEFINITIONS.md#source-48)

<a id="source-53"></a>
### `QuantumOracle.BasisLookup.Encoding`

[`QuantumOracle/Model/Database.lean`, lines 446–447](../QuantumOracle/Model/Database.lean#L446-L447) · `type`

```lean
/-- A representation by distinct bit strings, as required in Section 2.1. -/
abbrev Encoding (N w : ℕ) := Fin N ↪ Bits w
```

[This excerpt in the complete list](DEFINITIONS.md#source-53)

## Admissible algorithms and their two executions

The two oracles run the same algorithm, with its initial state, workspace gates, and schedule of ordinary or marked queries.

<a id="source-60"></a>
### `QuantumOracle.ExactCoherentQuery.Args`

[`QuantumOracle/Model/ExactCoherentQuery.lean`, lines 19–20](../QuantumOracle/Model/ExactCoherentQuery.lean#L19-L20) · `type`

```lean
/-- The enable, direction, input, marker and answer registers. -/
abbrev Args (N w : ℕ) := Bool × ((Bool × Fin N) × (Bool × Bits w))
```

[This excerpt in the complete list](DEFINITIONS.md#source-60)

<a id="source-31"></a>
### `QuantumOracle.ConcreteExperiment.Algorithm`

[`QuantumOracle/Model/ConcreteAlgorithm.lean`, lines 17–25](../QuantumOracle/Model/ConcreteAlgorithm.lean#L17-L25) · `type`

```lean
/-- An algorithm in the finite unitary query model. -/
structure Algorithm (N w : ℕ) where
  auxDim : ℕ
  queries : ℕ
  marked : ℕ → Bool
  gates : ℕ → EuclideanSpace ℂ (Workspace (Fin auxDim) N w) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (Workspace (Fin auxDim) N w)
  initial : EuclideanSpace ℂ (Workspace (Fin auxDim) N w)
  normalized : ‖initial‖ = 1
```

<details>
<summary>Declarations from this source command</summary>

- `QuantumOracle.ConcreteExperiment.Algorithm`
- `QuantumOracle.ConcreteExperiment.Algorithm.auxDim`
- `QuantumOracle.ConcreteExperiment.Algorithm.gates`
- `QuantumOracle.ConcreteExperiment.Algorithm.initial`
- `QuantumOracle.ConcreteExperiment.Algorithm.marked`
- `QuantumOracle.ConcreteExperiment.Algorithm.mk`
- `QuantumOracle.ConcreteExperiment.Algorithm.queries`

</details>

[This excerpt in the complete list](DEFINITIONS.md#source-31)

<a id="source-64"></a>
### `QuantumOracle.ExactExecution.initial`

[`QuantumOracle/Model/ExactExecution.lean`, lines 21–24](../QuantumOracle/Model/ExactExecution.lean#L21-L24) · `definition`

```lean
/-- Tensor a workspace state with the uniform permutation state. -/
def initial (N : ℕ) (φ : EuclideanSpace ℂ A) :
    EuclideanSpace ℂ (A × Perm N) :=
  WithLp.toLp 2 (fun aπ => φ aπ.1 * ConsistentState.vector Database.empty aπ.2)
```

[This excerpt in the complete list](DEFINITIONS.md#source-64)

<a id="source-66"></a>
### `QuantumOracle.ExactExecution.run`

[`QuantumOracle/Model/ExactExecution.lean`, lines 72–81](../QuantumOracle/Model/ExactExecution.lean#L72-L81) · `definition`

```lean
/-- Apply a workspace unitary before the first query and after each subsequent query. The
schedule specifies which queries are marked. -/
def run (encode : Encoding N w) (marked : ℕ → Bool)
    (gates : ℕ → EuclideanSpace ℂ (Workspace Aux N w) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Workspace Aux N w))
    (φ : EuclideanSpace ℂ (Workspace Aux N w)) :
    ℕ → EuclideanSpace ℂ (Workspace Aux N w × Perm N)
  | 0 => onWorkspace (Perm N) (gates 0).toLinearEquiv.toLinearMap (initial N φ)
  | q + 1 => onWorkspace (Perm N) (gates (q + 1)).toLinearEquiv.toLinearMap
      (liftedQuery Aux encode (marked q) (run encode marked gates φ q))
```

<details>
<summary>Declarations from this source command</summary>

- `QuantumOracle.ExactExecution.run`
- `QuantumOracle.ExactExecution.run._f`
- `QuantumOracle.ExactExecution.run.match_1`

</details>

[This excerpt in the complete list](DEFINITIONS.md#source-66)

<a id="source-12"></a>
### `QuantumOracle.CompressedExecution.initial`

[`QuantumOracle/Model/CompressedExecution.lean`, lines 23–25](../QuantumOracle/Model/CompressedExecution.lean#L23-L25) · `definition`

```lean
/-- A workspace vector tensored with the empty database state. -/
def initial (N : ℕ) (φ : EuclideanSpace ℂ A) :
    EuclideanSpace ℂ (A × Database N) := BlockSupport.emptyState φ
```

[This excerpt in the complete list](DEFINITIONS.md#source-12)

<a id="source-14"></a>
### `QuantumOracle.CompressedExecution.run`

[`QuantumOracle/Model/CompressedExecution.lean`, lines 100–108](../QuantumOracle/Model/CompressedExecution.lean#L100-L108) · `definition`

```lean
/-- Run the compressed oracle, applying a workspace unitary initially and after each query. -/
def run (encode : Encoding N w) (marked : ℕ → Bool)
    (gates : ℕ → EuclideanSpace ℂ (Workspace Aux N w) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Workspace Aux N w))
    (φ : EuclideanSpace ℂ (Workspace Aux N w)) :
    ℕ → EuclideanSpace ℂ (Workspace Aux N w × Database N)
  | 0 => onWorkspace (Database N) (gates 0).toLinearEquiv.toLinearMap (initial N φ)
  | q + 1 => onWorkspace (Database N) (gates (q + 1)).toLinearEquiv.toLinearMap
      (liftedQuery Aux encode (marked q) (run encode marked gates φ q))
```

<details>
<summary>Declarations from this source command</summary>

- `QuantumOracle.CompressedExecution.run`
- `QuantumOracle.CompressedExecution.run._f`
- `QuantumOracle.CompressedExecution.run.match_1`

</details>

[This excerpt in the complete list](DEFINITIONS.md#source-14)

<a id="source-33"></a>
### `QuantumOracle.ConcreteExperiment.exactVector`

[`QuantumOracle/Model/ConcreteExperiment.lean`, lines 22–24](../QuantumOracle/Model/ConcreteExperiment.lean#L22-L24) · `definition`

```lean
def exactVector (encode : BasisLookup.Encoding N w) (a : Algorithm N w) :
    EuclideanSpace ℂ (a.Workspace × Perm N) :=
  ExactExecution.run encode a.marked a.gates a.initial a.queries
```

[This excerpt in the complete list](DEFINITIONS.md#source-33)

<a id="source-34"></a>
### `QuantumOracle.ConcreteExperiment.compressedVector`

[`QuantumOracle/Model/ConcreteExperiment.lean`, lines 26–28](../QuantumOracle/Model/ConcreteExperiment.lean#L26-L28) · `definition`

```lean
def compressedVector (encode : BasisLookup.Encoding N w) (a : Algorithm N w) :
    EuclideanSpace ℂ (a.Workspace × Database N) :=
  CompressedExecution.run encode a.marked a.gates a.initial a.queries
```

[This excerpt in the complete list](DEFINITIONS.md#source-34)

## Query and compression operators

A compressed query decompresses the database, performs the lookup, and compresses the database again. The direction register selects a forward or inverse query.

<a id="source-61"></a>
### `QuantumOracle.ExactCoherentQuery.argumentBasis`

[`QuantumOracle/Model/ExactCoherentQuery.lean`, lines 54–59](../QuantumOracle/Model/ExactCoherentQuery.lean#L54-L59) · `definition`

```lean
/-- For a fixed permutation, the query arguments control the reversible answer update. -/
def argumentBasis (encode : Encoding N w) (marked : Bool)
    (π : Equiv.Perm (Fin N)) : Equiv.Perm (Args N w) :=
  BasisLookup.controlled (Query.indexedBasis fun ix : Bool × Fin N =>
    Equiv.prodCongr (bitXorPerm marked)
      (xorPerm (encode (permutationAnswer ix.1 π ix.2))))
```

[This excerpt in the complete list](DEFINITIONS.md#source-61)

<a id="source-62"></a>
### `QuantumOracle.ExactCoherentQuery.queryBasis`

[`QuantumOracle/Model/ExactCoherentQuery.lean`, lines 75–78](../QuantumOracle/Model/ExactCoherentQuery.lean#L75-L78) · `definition`

```lean
/-- The query permutes the basis states while preserving the permutation register. -/
def queryBasis (encode : Encoding N w) (marked : Bool) :
    Equiv.Perm (Args N w × Equiv.Perm (Fin N)) :=
  Query.registerBasis (argumentBasis encode marked)
```

[This excerpt in the complete list](DEFINITIONS.md#source-62)

<a id="source-63"></a>
### `QuantumOracle.ExactCoherentQuery.query`

[`QuantumOracle/Model/ExactCoherentQuery.lean`, lines 105–109](../QuantumOracle/Model/ExactCoherentQuery.lean#L105-L109) · `definition`

```lean
/-- The ordinary and marked query operators on the same registers. -/
def query (encode : Encoding N w) (marked : Bool) :
    EuclideanSpace ℂ (Args N w × Equiv.Perm (Fin N)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Args N w × Equiv.Perm (Fin N)) :=
  Query.linearLift (queryBasis encode marked)
```

[This excerpt in the complete list](DEFINITIONS.md#source-63)

<a id="source-22"></a>
### `QuantumOracle.Compression.pC`

[`QuantumOracle/Model/Compression.lean`, lines 34–37](../QuantumOracle/Model/Compression.lean#L34-L37) · `definition`

```lean
/-- Carolan's permutation compression at `x` . -/
def pC (x : Fin N) : State N ≃ₗᵢ[ℂ] State N :=
  BlockOperator.transport (databaseEquiv x)
    (fun J => CompressionBlock.compression (Fresh J.val))
```

[This excerpt in the complete list](DEFINITIONS.md#source-22)

<a id="source-16"></a>
### `QuantumOracle.CompressedQuery.ordinary`

[`QuantumOracle/Model/CompressedQuery.lean`, lines 41–46](../QuantumOracle/Model/CompressedQuery.lean#L41-L46) · `definition`

```lean
/-- The forward compressed query with ordinary lookup. -/
@[irreducible] def ordinary (encode : Encoding N w) (x : Fin N) :
    EuclideanSpace ℂ (Bits w × Database N) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Bits w × Database N) :=
  (compression (Bits w) x).trans
    ((Query.ordinaryLookup encode x).trans (compression (Bits w) x))
```

[This excerpt in the complete list](DEFINITIONS.md#source-16)

<a id="source-17"></a>
### `QuantumOracle.CompressedQuery.marked`

[`QuantumOracle/Model/CompressedQuery.lean`, lines 48–53](../QuantumOracle/Model/CompressedQuery.lean#L48-L53) · `definition`

```lean
/-- The forward compressed query with marked lookup. -/
@[irreducible] def marked (encode : Encoding N w) (x : Fin N) :
    EuclideanSpace ℂ ((Bool × Bits w) × Database N) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Bool × Bits w) × Database N) :=
  (compression (Bool × Bits w) x).trans
    ((Query.markedLookup encode x).trans (compression (Bool × Bits w) x))
```

[This excerpt in the complete list](DEFINITIONS.md#source-17)

<a id="source-19"></a>
### `QuantumOracle.CompressedQuery.inverseOrdinary`

[`QuantumOracle/Model/CompressedQuery.lean`, lines 74–77](../QuantumOracle/Model/CompressedQuery.lean#L74-L77) · `definition`

```lean
def inverseOrdinary (encode : Encoding N w) (x : Fin N) :
    EuclideanSpace ℂ (Bits w × Database N) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Bits w × Database N) :=
  (flip (Bits w)).trans ((ordinary encode x).trans (flip (Bits w)))
```

[This excerpt in the complete list](DEFINITIONS.md#source-19)

<a id="source-20"></a>
### `QuantumOracle.CompressedQuery.inverseMarked`

[`QuantumOracle/Model/CompressedQuery.lean`, lines 79–82](../QuantumOracle/Model/CompressedQuery.lean#L79-L82) · `definition`

```lean
def inverseMarked (encode : Encoding N w) (x : Fin N) :
    EuclideanSpace ℂ ((Bool × Bits w) × Database N) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Bool × Bits w) × Database N) :=
  (flip (Bool × Bits w)).trans ((marked encode x).trans (flip (Bool × Bits w)))
```

[This excerpt in the complete list](DEFINITIONS.md#source-20)

<a id="source-8"></a>
### `QuantumOracle.CompressedCoherentQuery.branch`

[`QuantumOracle/Model/CompressedCoherentQuery.lean`, lines 39–45](../QuantumOracle/Model/CompressedCoherentQuery.lean#L39-L45) · `definition`

```lean
/-- A query at a fixed input and direction, with a marker and response register. -/
def branch (encode : Encoding N w) (marked inverse : Bool) (x : Fin N) :
    State (Bool × Bits w) N ≃ₗᵢ[ℂ] State (Bool × Bits w) N :=
  if marked then
    if inverse then CompressedQuery.inverseMarked encode x
    else CompressedQuery.marked encode x
  else ordinaryWithMarker encode inverse x
```

[This excerpt in the complete list](DEFINITIONS.md#source-8)

<a id="source-10"></a>
### `QuantumOracle.CompressedCoherentQuery.query`

[`QuantumOracle/Model/CompressedCoherentQuery.lean`, lines 75–81](../QuantumOracle/Model/CompressedCoherentQuery.lean#L75-L81) · `definition`

```lean
/-- The controlled compressed query on `ExactCoherentQuery.Args` . -/
def query (encode : Encoding N w) (marked : Bool) :
    State (Args N w) N ≃ₗᵢ[ℂ] State (Args N w) N :=
  let R := Query.linearLift (controlsEquiv (N := N) (w := w))
  R.trans ((BlockOperator.family (fun c : Bool × (Bool × Fin N) =>
    if c.1 then branch encode marked c.2.1 c.2.2
    else LinearIsometryEquiv.refl ℂ _)).trans R.symm)
```

[This excerpt in the complete list](DEFINITIONS.md#source-10)

## Output, discarded registers, and distance quantifiers

Tracing out the discarded registers gives the two output states. For each algorithm, Dist takes the infimum over their common purifications. It then takes the supremum over algorithms.

<a id="source-86"></a>
### `QuantumOracle.OutputExperiment.Algorithm`

[`QuantumOracle/Model/OutputExperiment.lean`, lines 23–31](../QuantumOracle/Model/OutputExperiment.lean#L23-L31) · `type`

```lean
/-- A finite unitary algorithm with a factorization of its final workspace into retained and
discarded registers. -/
structure Algorithm (N w : ℕ) where
  base : ConcreteExperiment.Algorithm N w
  Output : Type
  Discard : Type
  outputFintype : Fintype Output
  discardFintype : Fintype Discard
  split : base.Workspace ≃ Output × Discard
```

<details>
<summary>Declarations from this source command</summary>

- `QuantumOracle.OutputExperiment.Algorithm`
- `QuantumOracle.OutputExperiment.Algorithm.Discard`
- `QuantumOracle.OutputExperiment.Algorithm.Output`
- `QuantumOracle.OutputExperiment.Algorithm.base`
- `QuantumOracle.OutputExperiment.Algorithm.discardFintype`
- `QuantumOracle.OutputExperiment.Algorithm.mk`
- `QuantumOracle.OutputExperiment.Algorithm.outputFintype`
- `QuantumOracle.OutputExperiment.Algorithm.split`

</details>

[This excerpt in the complete list](DEFINITIONS.md#source-86)

<a id="source-85"></a>
### `QuantumOracle.OutputDiscard.discardVector`

[`QuantumOracle/Model/OutputDiscard.lean`, lines 23–24](../QuantumOracle/Model/OutputDiscard.lean#L23-L24) · `definition`

```lean
def discardVector (e : A ≃ B × D) (ψ : EuclideanSpace ℂ (A × O)) :
    EuclideanSpace ℂ (B × (D × O)) := discardIsometry e ψ
```

[This excerpt in the complete list](DEFINITIONS.md#source-85)

<a id="source-89"></a>
### `QuantumOracle.OutputExperiment.exactFinal`

[`QuantumOracle/Model/OutputExperiment.lean`, lines 60–61](../QuantumOracle/Model/OutputExperiment.lean#L60-L61) · `definition`

```lean
def exactFinal (encode : BasisLookup.Encoding N w) (a : Algorithm N w) :
    ReducedState (Fintype.card a.Output) := reducedFin (exactVector encode a)
```

[This excerpt in the complete list](DEFINITIONS.md#source-89)

<a id="source-90"></a>
### `QuantumOracle.OutputExperiment.compressedFinal`

[`QuantumOracle/Model/OutputExperiment.lean`, lines 63–64](../QuantumOracle/Model/OutputExperiment.lean#L63-L64) · `definition`

```lean
def compressedFinal (encode : BasisLookup.Encoding N w) (a : Algorithm N w) :
    ReducedState (Fintype.card a.Output) := reducedFin (compressedVector encode a)
```

[This excerpt in the complete list](DEFINITIONS.md#source-90)

<a id="source-104"></a>
### `QuantumOracle.ExperimentFamily`

[`QuantumOracle/Model/PurificationDistance.lean`, lines 70–76](../QuantumOracle/Model/PurificationDistance.lean#L70-L76) · `type`

```lean
/-- A family of algorithms with a query count and two final reduced states for each algorithm. -/
structure ExperimentFamily (Algorithm : Type*) where
  queries : Algorithm → ℕ
  workspaceDim : Algorithm → ℕ
  exactFinal : (a : Algorithm) → ReducedState (workspaceDim a)
  compressedFinal : (a : Algorithm) → ReducedState (workspaceDim a)
  hasPurifications : ∀ a, Nonempty (CommonPurification (exactFinal a) (compressedFinal a))
```

<details>
<summary>Declarations from this source command</summary>

- `QuantumOracle.ExperimentFamily`
- `QuantumOracle.ExperimentFamily.compressedFinal`
- `QuantumOracle.ExperimentFamily.exactFinal`
- `QuantumOracle.ExperimentFamily.mk`
- `QuantumOracle.ExperimentFamily.queries`
- `QuantumOracle.ExperimentFamily.workspaceDim`

</details>

[This excerpt in the complete list](DEFINITIONS.md#source-104)

<a id="source-91"></a>
### `QuantumOracle.OutputExperiment.family`

[`QuantumOracle/Model/OutputExperiment.lean`, lines 112–117](../QuantumOracle/Model/OutputExperiment.lean#L112-L117) · `definition`

```lean
def family (encode : BasisLookup.Encoding N w) : ExperimentFamily (Algorithm N w) where
  queries a := a.base.queries
  workspaceDim a := Fintype.card a.Output
  exactFinal := exactFinal encode
  compressedFinal := compressedFinal encode
  hasPurifications a := ⟨purification encode a⟩
```

[This excerpt in the complete list](DEFINITIONS.md#source-91)

<a id="source-105"></a>
### `QuantumOracle.ExperimentFamily.Dist`

[`QuantumOracle/Model/PurificationDistance.lean`, lines 78–82](../QuantumOracle/Model/PurificationDistance.lean#L78-L82) · `definition`

```lean
/-- The supremum of the purification distance over admissible algorithms with the specified query
limit. -/
def ExperimentFamily.Dist {Algorithm : Type*} (F : ExperimentFamily Algorithm) (q : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ a, F.queries a ≤ q ∧
    r = purificationDistance (F.exactFinal a) (F.compressedFinal a)}
```

[This excerpt in the complete list](DEFINITIONS.md#source-105)

<a id="source-92"></a>
### `QuantumOracle.OutputExperiment.Dist`

[`QuantumOracle/Model/OutputExperiment.lean`, lines 119–120](../QuantumOracle/Model/OutputExperiment.lean#L119-L120) · `definition`

```lean
/-- Worst-case purification distance over algorithms and choices of final output register. -/
def Dist (encode : BasisLookup.Encoding N w) (q : ℕ) : ℝ := (family encode).Dist q
```

[This excerpt in the complete list](DEFINITIONS.md#source-92)

## The explicit isometry W and the theorem's purification pair

Polar normalization of the extension map on the harmonic layers gives the isometry W. Applying W to the exact final state yields a purification in the same space as the compressed final state.

<a id="source-71"></a>
### `QuantumOracle.ExtensionOperator.T`

[`QuantumOracle/Model/ExtensionOperator.lean`, lines 35–38](../QuantumOracle/Model/ExtensionOperator.lean#L35-L38) · `definition`

```lean
/-- The completion map from size-t database states to permutation states. -/
def T (N t : ℕ) :
    EuclideanSpace ℂ (Level N t) →ₗ[ℂ] EuclideanSpace ℂ (Perm N) :=
  (matrix N t).toEuclideanLin
```

[This excerpt in the complete list](DEFINITIONS.md#source-71)

<a id="source-78"></a>
### `QuantumOracle.KnowledgeSpace.K`

[`QuantumOracle/Model/KnowledgeSpace.lean`, lines 20–22](../QuantumOracle/Model/KnowledgeSpace.lean#L20-L22) · `definition`

```lean
/-- The span of completion states of size-t databases. -/
def K (N t : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Perm N)) :=
  Submodule.span ℂ (Set.range (fun I : ExtensionOperator.Level N t => vector I.val))
```

[This excerpt in the complete list](DEFINITIONS.md#source-78)

<a id="source-75"></a>
### `QuantumOracle.HarmonicLayers.H`

[`QuantumOracle/Model/HarmonicLayers.lean`, lines 18–22](../QuantumOracle/Model/HarmonicLayers.lean#L18-L22) · `definition`

```lean
/-- Degree zero is the uniform line. Higher degrees are the successive orthogonal increments of
the knowledge spaces. -/
def H (N : ℕ) : ℕ → Submodule ℂ (EuclideanSpace ℂ (Perm N))
  | 0 => K N 0
  | t + 1 => K N (t + 1) ⊓ (K N t)ᗮ
```

<details>
<summary>Declarations from this source command</summary>

- `QuantumOracle.HarmonicLayers.H`
- `QuantumOracle.HarmonicLayers.H.match_1`

</details>

[This excerpt in the complete list](DEFINITIONS.md#source-75)

<a id="source-113"></a>
### `QuantumOracle.RawHarmonic.raw`

[`QuantumOracle/Model/RawHarmonic.lean`, lines 23–26](../QuantumOracle/Model/RawHarmonic.lean#L23-L26) · `definition`

```lean
/-- Apply the adjoint completion map and extend the result by zero outside its database size. -/
def raw (N t : ℕ) :
    EuclideanSpace ℂ (Perm N) →ₗ[ℂ] Compression.State N :=
  (LevelEmbedding.embed N t).toLinearMap.comp (T N t).adjoint
```

[This excerpt in the complete list](DEFINITIONS.md#source-113)

<a id="source-112"></a>
### `QuantumOracle.RawEmbedding.total`

[`QuantumOracle/Model/RawEmbedding.lean`, lines 24–26](../QuantumOracle/Model/RawEmbedding.lean#L24-L26) · `definition`

```lean
/-- Sum the database vectors obtained from the orthogonal degree components. -/
def total (N : ℕ) : EuclideanSpace ℂ (Perm N) →ₗ[ℂ] Compression.State N :=
  ∑ i : Fin (N + 1), (raw N i.val).comp (H N i.val).starProjection.toLinearMap
```

[This excerpt in the complete list](DEFINITIONS.md#source-112)

<a id="source-80"></a>
### `QuantumOracle.MatrixPolar.gramSqrt`

[`QuantumOracle/Model/MatrixPolar.lean`, lines 21–22](../QuantumOracle/Model/MatrixPolar.lean#L21-L22) · `definition`

```lean
/-- The canonical positive square root of the domain Gram matrix. -/
def gramSqrt (A : Matrix R C ℂ) : Matrix C C ℂ := CFC.sqrt (Aᴴ * A)
```

[This excerpt in the complete list](DEFINITIONS.md#source-80)

<a id="source-81"></a>
### `QuantumOracle.MatrixPolar.normalize`

[`QuantumOracle/Model/MatrixPolar.lean`, lines 24–25](../QuantumOracle/Model/MatrixPolar.lean#L24-L25) · `definition`

```lean
/-- Multiply the matrix by the inverse positive square root of its Gram matrix. -/
def normalize (A : Matrix R C ℂ) : Matrix R C ℂ := A * (gramSqrt A)⁻¹
```

[This excerpt in the complete list](DEFINITIONS.md#source-81)

<a id="source-96"></a>
### `QuantumOracle.PolarEmbedding.candidate`

[`QuantumOracle/Model/PolarEmbedding.lean`, lines 46–49](../QuantumOracle/Model/PolarEmbedding.lean#L46-L49) · `definition`

```lean
/-- The permutation-state isometry obtained by polar normalization. -/
def candidate (N : ℕ) :
    EuclideanSpace ℂ (Perm N) →ₗᵢ[ℂ] Compression.State N :=
  MatrixPolar.isometry (matrix N) (matrix_mulVec_injective N)
```

[This excerpt in the complete list](DEFINITIONS.md#source-96)

<a id="source-114"></a>
### `QuantumOracle.FiniteSoundnessWitness.outputPurification`

[`QuantumOracle/Model/SoundnessPurification.lean`, lines 49–67](../QuantumOracle/Model/SoundnessPurification.lean#L49-L67) · `definition`

```lean
/-- Reassign the discarded coordinates to the common database ancilla. -/
def outputPurification (encode : BasisLookup.Encoding N w)
    (a : OutputExperiment.Algorithm N w) :
    CommonPurification (OutputExperiment.exactFinal encode a)
      (OutputExperiment.compressedFinal encode a) where
  ancillaDim := Fintype.card (a.Discard × Database N)
  exactVector := coordinateState (discardVector a.split
    (onOracle a.base.Workspace (PolarEmbedding.candidate N)
      (ConcreteExperiment.exactVector encode a.base)))
  compressedVector := coordinateState (OutputExperiment.compressedVector encode a)
  exact_normalized := by
    rw [coordinateState_norm, norm_discardVector, norm_onOracle,
      ConcreteExperiment.exactVector_normalized]
  compressed_normalized := by
    rw [coordinateState_norm, OutputExperiment.compressedVector_normalized]
  exact_reduction := by
    rw [reducedState_coordinateState, reducedFin_discardVector, reducedFin_onOracle]
    exact (OutputExperiment.exactFinal_eq_discardMatrix encode a).symm
  compressed_reduction := reducedState_coordinateState _
```

[This excerpt in the complete list](DEFINITIONS.md#source-114)

## Orthogonal projection on the final output

The output projection acts as the identity on the ancillary space. The norm of the projected vector is the square root of the acceptance probability.

<a id="source-97"></a>
### `QuantumOracle.ProjectorPurification.project`

[`QuantumOracle/Model/ProjectorPurification.lean`, lines 24–27](../QuantumOracle/Model/ProjectorPurification.lean#L24-L27) · `definition`

```lean
/-- Apply the orthogonal projection to the output factor of the joint vector. -/
def project (P : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    PureState d n →ₗ[ℂ] PureState d n :=
  onWorkspace (Fin n) P.starProjection.toLinearMap
```

[This excerpt in the complete list](DEFINITIONS.md#source-97)

