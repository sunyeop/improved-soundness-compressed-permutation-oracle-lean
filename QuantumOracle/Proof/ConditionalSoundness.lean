import QuantumOracle.Proof.Hybrid
import QuantumOracle.Model.PurificationDistance

/-!
# From query errors to output distance

The hybrid bound gives a pair of final purifications whose distance bounds the output
distance. `FiniteSoundness` applies this result to the two oracle experiments.
-/

noncomputable section

namespace QuantumOracle

/-- Two executions together with purifications of their reduced output states. -/
structure PurifiedRunPair {d : ℕ} (ρ σ : ReducedState d) (m : ℕ) where
  purification : CommonPurification ρ σ
  exactStep : ℕ → PureState d purification.ancillaDim → PureState d purification.ancillaDim
  compressedStep : ℕ → PureState d purification.ancillaDim → PureState d purification.ancillaDim
  initial : PureState d purification.ancillaDim
  exact_final : evolution exactStep initial m = purification.exactVector
  compressed_final : evolution compressedStep initial m = purification.compressedVector

/-- Sum the one-query errors on the exact prefixes. -/
theorem PurifiedRunPair.conditional_distance_le {d m : ℕ} {ρ σ : ReducedState d}
    (run : PurifiedRunPair ρ σ m) (N : ℕ)
    (hc : ∀ j < m, Isometry (run.compressedStep j))
    (he : ∀ j < m,
      dist (run.exactStep j (evolution run.exactStep run.initial j))
        (run.compressedStep j (evolution run.exactStep run.initial j)) ≤
      4 / Real.sqrt (N : ℝ)) :
    run.purification.distance ≤ 4 * (m : ℝ) / Real.sqrt (N : ℝ) := by
  have h := conditional_evolution_four_mul_div_sqrt
    run.exactStep run.compressedStep run.initial m N hc he
  rw [run.exact_final, run.compressed_final, dist_eq_norm] at h
  exact h

/-- A uniform one-query bound gives the final distance bound for a pair of purifications
under isometric compressed steps. -/
theorem ExperimentFamily.conditional_soundness {Algorithm : Type*}
    (F : ExperimentFamily Algorithm) (q N : ℕ)
    (hne : ∃ a, F.queries a ≤ q)
    (runs : ∀ a, PurifiedRunPair (F.exactFinal a) (F.compressedFinal a) (F.queries a))
    (hc : ∀ a, F.queries a ≤ q → ∀ j < F.queries a,
      Isometry ((runs a).compressedStep j))
    (he : ∀ a, F.queries a ≤ q → ∀ j < F.queries a,
      dist ((runs a).exactStep j (evolution (runs a).exactStep (runs a).initial j))
        ((runs a).compressedStep j (evolution (runs a).exactStep (runs a).initial j)) ≤
      4 / Real.sqrt (N : ℝ)) :
    F.Dist q ≤ 4 * (q : ℝ) / Real.sqrt (N : ℝ) := by
  apply F.dist_le_of_witnesses q _ hne
  intro a ha
  refine ⟨(runs a).purification, ?_⟩
  calc
    (runs a).purification.distance ≤
        4 * (F.queries a : ℝ) / Real.sqrt (N : ℝ) :=
      (runs a).conditional_distance_le N (hc a ha) (he a ha)
    _ ≤ 4 * (q : ℝ) / Real.sqrt (N : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) (by norm_num))
        (Real.sqrt_nonneg _)

/-- The bound on `q` ensures that the local estimate applies at every post-query level
`j + 1`. -/
theorem ExperimentFamily.conditional_soundness_in_range {Algorithm : Type*}
    (F : ExperimentFamily Algorithm) (q N : ℕ) (hq : 4 * q ≤ N)
    (hne : ∃ a, F.queries a ≤ q)
    (runs : ∀ a, PurifiedRunPair (F.exactFinal a) (F.compressedFinal a) (F.queries a))
    (hc : ∀ a, F.queries a ≤ q → ∀ j < F.queries a,
      Isometry ((runs a).compressedStep j))
    (he : ∀ a, F.queries a ≤ q → ∀ j < F.queries a, 4 * (j + 1) ≤ N →
      dist ((runs a).exactStep j (evolution (runs a).exactStep (runs a).initial j))
        ((runs a).compressedStep j (evolution (runs a).exactStep (runs a).initial j)) ≤
      4 / Real.sqrt (N : ℝ)) :
    F.Dist q ≤ 4 * (q : ℝ) / Real.sqrt (N : ℝ) := by
  apply F.conditional_soundness q N hne runs hc
  intro a ha j hj
  apply he a ha j hj
  exact (Nat.mul_le_mul_left 4 ((Nat.succ_le_of_lt hj).trans ha)).trans hq

end QuantumOracle
