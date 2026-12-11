import QuantumOracle.Model.ConsistentState
import QuantumOracle.Model.CommonDatabases
import QuantumOracle.Model.FiniteIncidence

/-!
# The completion map and the kernel of its Gram operator

The map `T` sends a size-t database basis vector to the normalized superposition of its
permutation extensions. The entries of `T T†` are determined by the number of databases
consistent with two permutations.
-/

noncomputable section

namespace QuantumOracle.ExtensionOperator

open PermutationExtensions

attribute [local instance] Classical.propDecidable

abbrev Level (N t : ℕ) := Database.level N t

noncomputable instance levelFintype (N t : ℕ) : Fintype (Level N t) := by
  classical
  unfold Level Database.level
  infer_instance

def amplitude (N t : ℕ) : ℂ :=
  (((Real.sqrt ((N - t).factorial : ℝ))⁻¹ : ℝ) : ℂ)

/-- Each matrix column is the completion state of a database. -/
def matrix (N t : ℕ) : Matrix (Perm N) (Level N t) ℂ :=
  fun π I => ConsistentState.vector I.val π

/-- The completion map from size-t database states to permutation states. -/
def T (N t : ℕ) :
    EuclideanSpace ℂ (Level N t) →ₗ[ℂ] EuclideanSpace ℂ (Perm N) :=
  (matrix N t).toEuclideanLin

theorem matrix_eq_incidence (N t : ℕ) :
    matrix N t = FiniteIncidence.matrix (amplitude N t)
      (fun π (I : Level N t) => Extends I.val π) := by
  classical
  ext π I
  simp [matrix, FiniteIncidence.matrix, ConsistentState.vector_apply,
    ConsistentState.amplitude, amplitude, I.property]

/-- The image of a database basis vector is its completion state. -/
@[simp] theorem T_single (N t : ℕ) (I : Level N t) :
    T N t (EuclideanSpace.single I 1) = ConsistentState.vector I.val := by
  classical
  ext π
  change Matrix.mulVec (matrix N t) (Pi.single I 1) π = _
  rw [Matrix.mulVec_single_one]
  rfl

theorem amplitude_mul_star (N t : ℕ) :
    amplitude N t * star (amplitude N t) = (1 : ℂ) / ((N - t).factorial : ℂ) := by
  have h : (Real.sqrt ((N - t).factorial : ℝ))⁻¹ *
      (Real.sqrt ((N - t).factorial : ℝ))⁻¹ = ((N - t).factorial : ℝ)⁻¹ := by
    rw [← mul_inv, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa [amplitude] using congrArg Complex.ofReal h

def gramMatrix (N t : ℕ) : Matrix (Perm N) (Perm N) ℂ :=
  matrix N t * (matrix N t).conjTranspose

/-- An entry of the Gram matrix depends on the number of inputs on which the two permutations
agree. -/
theorem gramMatrix_entry {N : ℕ} (t : ℕ) (π σ : Perm N) :
    gramMatrix N t π σ =
      ((Nat.choose (CommonDatabases.agreeingInputs π σ).card t : ℕ) : ℂ) /
        ((N - t).factorial : ℂ) := by
  classical
  unfold gramMatrix
  rw [matrix_eq_incidence, FiniteIncidence.kernel_entry, amplitude_mul_star]
  rw [CommonDatabases.card_level_common]
  ring

/-- Express the Gram matrix entries through fixed points of the relative permutation. -/
theorem gramMatrix_entry_fixedPoints {N : ℕ} (t : ℕ) (π σ : Perm N) :
    gramMatrix N t π σ =
      ((Nat.choose (Fintype.card {x : Fin N // (σ.trans π.symm) x = x}) t : ℕ) : ℂ) /
        ((N - t).factorial : ℂ) := by
  rw [gramMatrix_entry, CommonDatabases.card_agreeingInputs_eq_fixedPoints]

/-- The Gram matrix represents the completion map composed with its adjoint. -/
theorem gramMatrix_operator (N t : ℕ) :
    (gramMatrix N t).toEuclideanLin = (T N t).comp (T N t).adjoint :=
  FiniteIncidence.gram_operator _

/-- An entry of the Gram operator on the permutation basis. -/
theorem T_adjoint_basis_entry {N : ℕ} (t : ℕ) (π σ : Perm N) :
    ((T N t).comp (T N t).adjoint) (EuclideanSpace.single σ 1) π =
      ((Nat.choose (Fintype.card {x : Fin N // (σ.trans π.symm) x = x}) t : ℕ) : ℂ) /
        ((N - t).factorial : ℂ) := by
  classical
  rw [← gramMatrix_operator]
  change Matrix.mulVec (gramMatrix N t) (Pi.single σ 1) π = _
  rw [Matrix.mulVec_single_one]
  exact gramMatrix_entry_fixedPoints t π σ

/-- Simultaneous relabeling of the inputs and outputs preserves the Gram matrix entries. -/
theorem gramMatrix_relabel {N : ℕ} (t : ℕ) (π σ α β : Perm N) :
    gramMatrix N t ((α.trans π).trans β) ((α.trans σ).trans β) =
      gramMatrix N t π σ := by
  rw [gramMatrix_entry, gramMatrix_entry, CommonDatabases.card_agreeingInputs_relabel]

end QuantumOracle.ExtensionOperator
