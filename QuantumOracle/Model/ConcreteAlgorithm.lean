import QuantumOracle.Model.ExactExecution

/-!
# Finite unitary query algorithms

The same algorithm runs against the exact and compressed oracles. Its data specify the
private workspace, normalized initial state, workspace unitaries, query count, and schedule
of ordinary and marked queries.
-/

noncomputable section

namespace QuantumOracle.ConcreteExperiment

open ExactCoherentQuery ExactExecution

/-- An algorithm in the finite unitary query model. -/
structure Algorithm (N w : ℕ) where
  auxDim : ℕ
  queries : ℕ
  marked : ℕ → Bool
  gates : ℕ → EuclideanSpace ℂ (Workspace (Fin auxDim) N w) ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ (Workspace (Fin auxDim) N w)
  initial : EuclideanSpace ℂ (Workspace (Fin auxDim) N w)
  normalized : ‖initial‖ = 1

abbrev Algorithm.Workspace {N w : ℕ} (a : Algorithm N w) :=
  ExactExecution.Workspace (Fin a.auxDim) N w

/-- An oracle-independent initial basis state for a zero-query algorithm. -/
def zeroQueryInitialState {N w : ℕ} (x : Fin N) :
    EuclideanSpace ℂ (ExactExecution.Workspace (Fin 1) N w) := by
  classical
  exact EuclideanSpace.single ((0 : Fin 1),
    (false, ((false, x), (false, fun _ => false)))) 1

theorem zeroQueryInitialState_norm {N w : ℕ} (x : Fin N) :
    ‖zeroQueryInitialState (w := w) x‖ = 1 := by
  classical
  simp [zeroQueryInitialState]

/-- A zero-query algorithm with identity workspace gates. -/
def zeroQueryAlgorithm {N w : ℕ} (x : Fin N) : Algorithm N w where
  auxDim := 1
  queries := 0
  marked := fun _ => false
  gates := fun _ => LinearIsometryEquiv.refl ℂ _
  initial := zeroQueryInitialState x
  normalized := zeroQueryInitialState_norm x

@[simp] theorem zeroQueryAlgorithm_queries {N w : ℕ} (x : Fin N) :
    (zeroQueryAlgorithm (w := w) x).queries = 0 := rfl

/-- For a positive domain size there is an algorithm using no queries. -/
theorem exists_algorithm_le {N w : ℕ} (hN : 0 < N) (q : ℕ) :
    ∃ a : Algorithm N w, a.queries ≤ q :=
  ⟨zeroQueryAlgorithm ⟨0, hN⟩, Nat.zero_le q⟩

end QuantumOracle.ConcreteExperiment
