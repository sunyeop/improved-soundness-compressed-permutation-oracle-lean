import QuantumOracle.Model.FinitePurification
import QuantumOracle.Model.ExactFinalState

/-!
# Density matrices of finite output registers

The reduced matrix of a joint vector is positive semidefinite and Hermitian. Its trace equals
the squared norm of the vector.
-/

noncomputable section

namespace QuantumOracle.FiniteDensity

open FinitePurification
open scoped ComplexOrder

variable {A O : Type*} [Fintype A] [Fintype O]

theorem reducedFin_posSemidef (ψ : EuclideanSpace ℂ (A × O)) :
    (reducedFin ψ).PosSemidef := by
  rw [← reducedState_coordinateState]
  exact ExactFinalState.reduced_posSemidef (coordinateState ψ)

theorem reducedFin_isHermitian (ψ : EuclideanSpace ℂ (A × O)) :
    (reducedFin ψ).IsHermitian := (reducedFin_posSemidef ψ).isHermitian

theorem trace_reducedFin (ψ : EuclideanSpace ℂ (A × O)) :
    Matrix.trace (reducedFin ψ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← reducedState_coordinateState]
  change Matrix.trace (HiddenIsometry.reduced (coordinateState ψ)) = _
  rw [ExactFinalState.trace_reduced, coordinateState_norm]

theorem trace_reducedFin_of_normalized (ψ : EuclideanSpace ℂ (A × O))
    (hψ : ‖ψ‖ = 1) : Matrix.trace (reducedFin ψ) = 1 := by
  rw [trace_reducedFin, hψ]
  norm_num

end QuantumOracle.FiniteDensity
