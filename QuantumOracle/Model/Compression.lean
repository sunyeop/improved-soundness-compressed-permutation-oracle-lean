import QuantumOracle.Model.CompressionIndex
import QuantumOracle.Model.CompressionBlock
import QuantumOracle.Model.BlockOperator

/-!
# Permutation compression

For a query at `x` , each block swaps its base database state with the uniform superposition
of its fresh extensions. Their orthogonal direct sum defines compression on the database
register.
-/

noncomputable section

namespace QuantumOracle.Compression

open CompressionIndex

variable {N : ℕ}

abbrev State (N : ℕ) := EuclideanSpace ℂ (Database N)

/-- Express the database basis in compression-block coordinates. -/
def reindex (x : Fin N) : State N ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Index x) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (databaseEquiv x)

def coordinates (x : Fin N) (ψ : State N) (J : Base x) :
    EuclideanSpace ℂ (Option (Fresh J.val)) :=
  BlockOperator.restrict (reindex x ψ) J

@[simp] theorem coordinates_apply (x : Fin N) (ψ : State N) (J : Base x)
    (o : Option (Fresh J.val)) : coordinates x ψ J o = ψ (decode x ⟨J, o⟩) := rfl

/-- Carolan's permutation compression at `x` . -/
def pC (x : Fin N) : State N ≃ₗᵢ[ℂ] State N :=
  BlockOperator.transport (databaseEquiv x)
    (fun J => CompressionBlock.compression (Fresh J.val))

theorem pC_isometry (x : Fin N) : Isometry (pC x) := (pC x).isometry

@[simp] theorem pC_involutive (x : Fin N) (ψ : State N) : pC x (pC x ψ) = ψ :=
  BlockOperator.transport_involutive (databaseEquiv x)
    (fun J : Base x => CompressionBlock.compression (Fresh J.val))
    (fun J v => CompressionBlock.compression_involutive (Fresh J.val) v) ψ

/-- On each block the compression operator acts by the local swap. -/
@[simp] theorem coordinates_pC (x : Fin N) (ψ : State N) (J : Base x) :
    coordinates x (pC x ψ) J =
      CompressionBlock.compression (Fresh J.val) (coordinates x ψ J) := by
  unfold coordinates reindex pC
  rw [BlockOperator.reindex_transport, BlockOperator.restrict_diagonal]

theorem pC_zero_block (x : Fin N) (ψ : State N) (J : Base x)
    (h : coordinates x ψ J = 0) : coordinates x (pC x ψ) J = 0 := by
  rw [coordinates_pC, h, map_zero]

/-- Within a block, compression takes the base state to the uniform extension state. -/
theorem pC_empty_block (x : Fin N) (ψ : State N) (J : Base x)
    (h : coordinates x ψ J = UniformState.emptyKet (Fresh J.val)) :
    coordinates x (pC x ψ) J = UniformState.extensionUniform (Fresh J.val) := by
  letI := fresh_nonempty J
  rw [coordinates_pC, h, CompressionBlock.compression_empty]

/-- Compression returns the uniform extension state to its base state. -/
theorem pC_uniform_block (x : Fin N) (ψ : State N) (J : Base x)
    (h : coordinates x ψ J = UniformState.extensionUniform (Fresh J.val)) :
    coordinates x (pC x ψ) J = UniformState.emptyKet (Fresh J.val) := by
  letI := fresh_nonempty J
  rw [coordinates_pC, h, CompressionBlock.compression_uniform]

end QuantumOracle.Compression
