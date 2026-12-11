import QuantumOracle.Model.UniformState
import QuantumOracle.Model.SwapReflection

/-!
# Compression within a database block

A reflection exchanges the base state and the uniform superposition of its extensions, and
fixes their common orthogonal complement. The extension index set is finite and nonempty.
-/

noncomputable section

namespace QuantumOracle.CompressionBlock

open UniformState
open scoped InnerProductSpace

/-- The local compression swap as a linear isometry. -/
def compression (α : Type*) [Fintype α] :
    EuclideanSpace ℂ (Option α) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option α) :=
  swapReflection (emptyKet α) (extensionUniform α)

@[simp] theorem compression_involutive (α : Type*) [Fintype α]
    (v : EuclideanSpace ℂ (Option α)) :
    compression α (compression α v) = v :=
  swapReflection_involutive _ _ _

@[simp] theorem compression_empty (α : Type*) [Fintype α] [Nonempty α] :
    compression α (emptyKet α) = extensionUniform α := by
  apply swapReflection_left
  · simp
  · simp

@[simp] theorem compression_uniform (α : Type*) [Fintype α] [Nonempty α] :
    compression α (extensionUniform α) = emptyKet α := by
  apply swapReflection_right
  · simp
  · simp

theorem compression_fixed (α : Type*) [Fintype α]
    (v : EuclideanSpace ℂ (Option α))
    (he : ⟪emptyKet α, v⟫_ℂ = 0) (hu : ⟪extensionUniform α, v⟫_ℂ = 0) :
    compression α v = v :=
  swapReflection_fixed _ _ _ he hu

theorem compression_apply (α : Type*) [Fintype α] [Nonempty α]
    (v : EuclideanSpace ℂ (Option α)) :
    compression α v =
      v + (⟪emptyKet α, v⟫_ℂ - ⟪extensionUniform α, v⟫_ℂ) •
        (extensionUniform α - emptyKet α) :=
  swapReflection_apply_of_orthonormal _ _ _ (emptyKet_norm α) (extensionUniform_norm α)
    (emptyKet_inner_extensionUniform α)

@[simp] theorem compression_norm (α : Type*) [Fintype α]
    (v : EuclideanSpace ℂ (Option α)) : ‖compression α v‖ = ‖v‖ :=
  (compression α).norm_map v

theorem compression_isometry (α : Type*) [Fintype α] : Isometry (compression α) :=
  (compression α).isometry

/-- The new base amplitude is the inner product with the uniform extension state. -/
theorem compression_apply_none (α : Type*) [Fintype α] [Nonempty α]
    (v : EuclideanSpace ℂ (Option α)) :
    compression α v none = ⟪extensionUniform α, v⟫_ℂ := by
  classical
  rw [compression_apply]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, emptyKet,
    EuclideanSpace.inner_single_left]

/-- Each extension receives the same rank-one correction. -/
theorem compression_apply_some (α : Type*) [Fintype α] [Nonempty α]
    (v : EuclideanSpace ℂ (Option α)) (a : α) :
    compression α v (some a) = v (some a) +
      (v none - ⟪extensionUniform α, v⟫_ℂ) * (amplitude α : ℂ) := by
  classical
  rw [compression_apply]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, emptyKet,
    EuclideanSpace.inner_single_left]

end QuantumOracle.CompressionBlock
