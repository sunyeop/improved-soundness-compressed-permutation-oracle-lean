import QuantumOracle.Model.SoundnessPurification
import QuantumOracle.Model.ProjectorPurification

/-!
# Soundness of the compressed permutation oracle

The two oracles run the same quantum algorithm. The algorithm specifies its
initial state, unitary gates and queries, together with the registers it retains
at the end. The theorem compares the two states on these output registers.
-/

namespace QuantumOracle

open FiniteSoundnessWitness ProjectorPurification

/-- Soundness for a permutation on `N > 0` points and an algorithm making at
most `q` queries, where `4 * q ≤ N`. The encoding assigns distinct `w`-bit
responses to the permutation points.

The isometry `W` embeds the exact final vector in the database space.
Together with the compressed final vector it gives the pair of output
purifications `p`. Their distance is at most `4q/√N`.

The same bound holds for `Dist`, which takes the supremum over the algorithms
and the infimum over common purifications for each algorithm. For any
output subspace `P`, the difference between the square roots of the two
acceptance probabilities is at most `Dist` in absolute value. -/
def SoundnessStatement : Prop :=
  ∀ (N w : ℕ) (encode : BasisLookup.Encoding N w) (_hN : 0 < N)
    (q : ℕ) (_hq : 4 * q ≤ N)
    (a : OutputExperiment.Algorithm N w) (_ha : a.base.queries ≤ q),
    let p := outputPurification encode a
    p.distance ≤ 4 * (q : ℝ) / Real.sqrt (N : ℝ) ∧
      OutputExperiment.Dist encode q ≤ 4 * (q : ℝ) / Real.sqrt (N : ℝ) ∧
      ∀ P : Submodule ℂ (EuclideanSpace ℂ (Fin (Fintype.card a.Output))),
        |‖project P p.exactVector‖ - ‖project P p.compressedVector‖| ≤
          OutputExperiment.Dist encode q

end QuantumOracle
