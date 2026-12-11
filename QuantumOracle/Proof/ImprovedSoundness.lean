import QuantumOracle.Proof.FiniteSoundnessWitness
import QuantumOracle.Model.ProjectorPurification

/-!
# Soundness of the compressed permutation oracle

For `N > 0` and `4 * q ≤ N`, `soundness` bounds the purification distance by `4q/√N` and
constructs a pair of purifications within that distance bound. For any final orthogonal
projector, the difference in projected norms is at most `Dist(q)`.

`OutputExperiment.Dist` takes the supremum over finite algorithms in the model and the
infimum over common finite purifications of their outputs. See
`docs/THEOREM_STATEMENT.md` for the correspondence with the manuscript.
-/

noncomputable section

namespace QuantumOracle.ImprovedSoundness

open ProjectorPurification FiniteSoundnessWitness

variable {N w : ℕ}

/-- The difference between projected norms is at most the purification distance.
`project P` acts as the identity on the common ancilla, so these norms depend only
on the reduced output states. -/
theorem projected_norm_difference_le_dist
    (encode : BasisLookup.Encoding N w) (q : ℕ)
    (a : OutputExperiment.Algorithm N w) (ha : a.base.queries ≤ q)
    (P : Submodule ℂ (EuclideanSpace ℂ (Fin (Fintype.card a.Output)))) :
    |‖project P (outputPurification encode a).exactVector‖ -
      ‖project P (outputPurification encode a).compressedVector‖| ≤
        OutputExperiment.Dist encode q :=
  (abs_project_norm_sub_le_purificationDistance P (outputPurification encode a)).trans
    (OutputExperiment.algorithm_distance_le_dist encode q a ha)

/-- The difference between projected norms is at most `Dist`, which is at most `4q/√N`
in the stated query range. -/
theorem projected_norm_difference_le_dist_le_four_mul_div_sqrt
    (encode : BasisLookup.Encoding N w) (hN : 0 < N) (q : ℕ) (hq : 4 * q ≤ N)
    (a : OutputExperiment.Algorithm N w) (ha : a.base.queries ≤ q)
    (P : Submodule ℂ (EuclideanSpace ℂ (Fin (Fintype.card a.Output)))) :
    (|‖project P (outputPurification encode a).exactVector‖ -
      ‖project P (outputPurification encode a).compressedVector‖| ≤
        OutputExperiment.Dist encode q) ∧
      OutputExperiment.Dist encode q ≤ 4 * (q : ℝ) / Real.sqrt (N : ℝ) :=
  ⟨projected_norm_difference_le_dist encode q a ha P,
    FiniteSoundness.dist_le_four_mul_div_sqrt encode hN q hq⟩

/-- Soundness of the compressed permutation oracle for `N > 0` and `4 * q ≤ N`.

`p` pairs the embedded final permutation state with the final compressed state, treating
the discarded output coordinates as part of the common ancilla. The theorem bounds the
distance of this pair, the supremum of the output purification distances over algorithms
using at most `q` queries, and the difference in projected norms for every final
orthogonal projector. -/
theorem soundness
    (encode : BasisLookup.Encoding N w) (hN : 0 < N) (q : ℕ) (hq : 4 * q ≤ N)
    (a : OutputExperiment.Algorithm N w) (ha : a.base.queries ≤ q) :
    let p := outputPurification encode a
    p.distance ≤ 4 * (q : ℝ) / Real.sqrt (N : ℝ) ∧
      OutputExperiment.Dist encode q ≤ 4 * (q : ℝ) / Real.sqrt (N : ℝ) ∧
      ∀ P : Submodule ℂ (EuclideanSpace ℂ (Fin (Fintype.card a.Output))),
        |‖project P p.exactVector‖ - ‖project P p.compressedVector‖| ≤
          OutputExperiment.Dist encode q :=
  ⟨outputPurification_distance_le encode hN q hq a ha,
    FiniteSoundness.dist_le_four_mul_div_sqrt encode hN q hq,
    fun P => projected_norm_difference_le_dist encode q a ha P⟩

end QuantumOracle.ImprovedSoundness
