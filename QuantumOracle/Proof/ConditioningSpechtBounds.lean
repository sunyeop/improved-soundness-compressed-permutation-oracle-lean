import QuantumOracle.Proof.ConditioningHookBounds
import QuantumOracle.Proof.SpechtSpectralFormula
import QuantumOracle.Proof.YoungBranchCases
import QuantumOracle.Proof.JointSpectralDecomposition

/-!
# Conditioning error on a pair of Specht components

When the residual partition is obtained from the full partition by deleting a corner,
their Specht components determine the two harmonic degrees and Gram eigenvalues. The
hook-product bounds then give the conditioning error on their joint component.
-/

noncomputable section

namespace QuantumOracle.ConditioningSpechtBounds

open PermutationExtensions SpechtFoundation HookRowFactorization
open AtlasKnownTheorems.HookLengthFormula

attribute [local irreducible] PolarEmbedding.candidate

variable {N : ℕ}

/-- The conditioning error on the full and residual Specht components is bounded in
either corner case. -/
theorem error_le (x : Fin (N + 1)) (la : Nat.Partition (N + 1)) (mu : Nat.Partition N)
    (hbranch : mu ∈ removeCorners la) (hsparse : 4 * (tail (diagram la)).card ≤ N + 1)
    {h : EuclideanSpace ℂ (Perm (N + 1))} (hh : h ∈ SpechtIsotypic.space (N + 1) la)
    (hres : ∀ y, ResidualAdjoint.restrict x y h ∈ SpechtIsotypic.space N mu) :
    ‖Conditioning.J x h - Compression.pC x (PolarEmbedding.candidate (N + 1) h)‖ ≤
      (2 / Real.sqrt (N + 1 : ℕ)) * ‖h‖ := by
  have hdegree := SpechtSpectralFormula.space_le_H_minimal (N + 1) la hh
  have hresdegree := fun y => SpechtSpectralFormula.space_le_H_minimal N mu (hres y)
  have hfull := SpechtSpectralFormula.gram_minimal (N + 1) la hh
  have hresgram := fun y => SpechtSpectralFormula.gram_minimal N mu (hres y)
  have hcard := SpechtMinimalMultiplicity.rowLen_add_tail_card (N + 1) la
  have hr : (diagram la).rowLen 0 = N + 1 - (tail (diagram la)).card := by omega
  rw [hr] at hfull
  rcases YoungBranchCases.branching_cases la mu hbranch with ⟨hrow, htail⟩ | ⟨hrow, c, htail⟩
  · have hm : (diagram mu).rowLen 0 = N + 1 - (tail (diagram la)).card - 1 := by omega
    simp only [htail] at hresdegree
    simp only [htail, hm] at hresgram
    exact ConditioningHookBounds.firstRow_error_le x (tail (diagram la)) hsparse
      hdegree hresdegree hfull hresgram
  · simp only [htail] at hresdegree
    simp only [htail, hrow, hr] at hresgram
    exact ConditioningHookBounds.tailCorner_error_le x (tail (diagram la)) c hsparse
      hdegree hresdegree hfull hresgram

/-- Apply the bound to the joint projection when the residual diagram is a corner
deletion. -/
theorem error_project_le (x : Fin (N + 1)) (la : Nat.Partition (N + 1))
    (mu : Nat.Partition N) (hbranch : mu ∈ removeCorners la)
    (hsparse : 4 * (tail (diagram la)).card ≤ N + 1)
    (h : EuclideanSpace ℂ (Perm (N + 1))) :
    ‖Conditioning.J x (JointSpectralDecomposition.project x (la, mu) h) -
        Compression.pC x (PolarEmbedding.candidate (N + 1)
          (JointSpectralDecomposition.project x (la, mu) h))‖ ≤
      (2 / Real.sqrt (N + 1 : ℕ)) * ‖JointSpectralDecomposition.project x (la, mu) h‖ := by
  have hp := JointSpectralDecomposition.project_mem x (la, mu) h
  exact error_le x la mu hbranch hsparse hp.1
    ((ResidualSpectralDecomposition.mem_space x mu _).mp hp.2)

end QuantumOracle.ConditioningSpechtBounds
