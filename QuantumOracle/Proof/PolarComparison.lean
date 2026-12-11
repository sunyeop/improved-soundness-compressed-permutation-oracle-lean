import QuantumOracle.Model.PolarEmbedding
import QuantumOracle.Proof.OutputComparison

/-!
# Comparing executions under the polar embedding

The polar isometry sends the uniform permutation state to the empty database. The hybrid
argument therefore bounds the distance between the final states in terms of the local
query error.
-/

noncomputable section

namespace QuantumOracle.PolarComparison

open ConcreteExperiment

variable {N w : ℕ}

/-- Difference between the next compressed query and the embedded exact query on an
exact prefix. -/
def localError (encode : BasisLookup.Encoding N w) (a : Algorithm N w) (j : ℕ) : ℝ :=
  ConcreteHybrid.localError encode (PolarEmbedding.candidate N) a j

/-- A bound on the local query errors under the polar embedding bounds the distance
between the final states. -/
theorem run_error_le (encode : BasisLookup.Encoding N w) (a : Algorithm N w)
    (q : ℕ) (ε : ℝ) (hlocal : ∀ j < q, localError encode a j ≤ ε) :
    ‖HiddenIsometry.onOracle a.Workspace (PolarEmbedding.candidate N)
        (ExactExecution.run encode a.marked a.gates a.initial q) -
      CompressedExecution.run encode a.marked a.gates a.initial q‖ ≤ (q : ℝ) * ε :=
  ConcreteHybrid.run_error_le encode (PolarEmbedding.candidate N)
    (PolarEmbedding.candidate_uniform N) a q ε hlocal

theorem vector_error_le (encode : BasisLookup.Encoding N w) (a : Algorithm N w)
    (ε : ℝ) (hlocal : ∀ j < a.queries, localError encode a j ≤ ε) :
    ‖HiddenIsometry.onOracle a.Workspace (PolarEmbedding.candidate N)
        (exactVector encode a) - compressedVector encode a‖ ≤ (a.queries : ℝ) * ε :=
  run_error_le encode a a.queries ε hlocal

/-- The local error bound for the polar embedding controls the distance for every final
output choice. -/
theorem dist_le_of_local_error (encode : BasisLookup.Encoding N w) (hN : 0 < N)
    (q : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hlocal : ∀ a : Algorithm N w, a.queries ≤ q →
      ∀ j < a.queries, localError encode a j ≤ ε) :
    OutputExperiment.Dist encode q ≤ (q : ℝ) * ε :=
  OutputExperiment.dist_le_of_local_error encode hN (PolarEmbedding.candidate N)
    (PolarEmbedding.candidate_uniform N) q ε hε hlocal

end QuantumOracle.PolarComparison
