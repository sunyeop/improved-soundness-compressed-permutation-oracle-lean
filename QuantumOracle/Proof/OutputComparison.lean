import QuantumOracle.Model.OutputExperiment
import QuantumOracle.Proof.ConcreteHybrid

/-!
# Bounds for the chosen output registers

A bound on the local query error gives a pair of final purifications and hence a bound
on the output distance.
-/

noncomputable section

namespace QuantumOracle.OutputExperiment

open PermutationExtensions

variable {N w : ℕ}

/-- The local query bound holds for every choice of the final output register.
`ImprovedSoundness.soundness` instantiates it with the polar embedding. -/
theorem dist_le_of_local_error (encode : BasisLookup.Encoding N w) (hN : 0 < N)
    (W : EuclideanSpace ℂ (Perm N) →ₗᵢ[ℂ] EuclideanSpace ℂ (Database N))
    (hinit : W (ConsistentState.vector Database.empty) = EuclideanSpace.single Database.empty 1)
    (q : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hlocal : ∀ a : ConcreteExperiment.Algorithm N w, a.queries ≤ q →
      ∀ j < a.queries, ConcreteHybrid.localError encode W a j ≤ ε) :
    Dist encode q ≤ (q : ℝ) * ε := by
  rw [dist_eq_retained encode hN]
  exact ConcreteHybrid.dist_le_of_local_error encode hN W hinit q ε hε hlocal

end QuantumOracle.OutputExperiment
