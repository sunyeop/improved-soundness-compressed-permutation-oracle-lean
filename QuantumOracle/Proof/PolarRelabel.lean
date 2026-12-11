import QuantumOracle.Proof.RelabelSymmetry
import QuantumOracle.Model.PolarEmbedding
import QuantumOracle.Proof.PolarUnitary

/-!
# Relabeling under the polar embedding

Relabeling the inputs and outputs permutes the bases of the permutation and database
registers. These maps are unitary, so the raw embedding's intertwining relation also
holds after polar normalization.
-/

noncomputable section

namespace QuantumOracle.PolarRelabel

open PermutationExtensions KernelEquivariance

variable {N : ℕ}

theorem isometry_intertwines_linearMap (α β : Perm N) :
    (PolarEmbedding.isometry N).toLinearMap.comp (relabelOperator α β).toLinearEquiv.toLinearMap =
      (DatabaseRelabel.operator α β).toLinearEquiv.toLinearMap.comp
        (PolarEmbedding.isometry N).toLinearMap := by
  apply PolarUnitary.isometry_intertwines (PolarEmbedding.matrix N)
    (PolarEmbedding.matrix_mulVec_injective N) (relabelOperator α β)
    (DatabaseRelabel.operator α β)
  rw [PolarEmbedding.matrix_operator]
  apply LinearMap.ext
  intro h
  exact RelabelSymmetry.total_intertwines α β h

/-- Relabeling inputs and outputs commutes with the normalized embedding. -/
theorem isometry_intertwines (α β : Perm N) (h : EuclideanSpace ℂ (Perm N)) :
    PolarEmbedding.isometry N (relabelOperator α β h) =
      DatabaseRelabel.operator α β (PolarEmbedding.isometry N h) :=
  LinearMap.congr_fun (isometry_intertwines_linearMap α β) h

theorem isometry_apply_relabel (α β : Perm N)
    (h : EuclideanSpace ℂ (Perm N)) (I : Database N) :
    PolarEmbedding.isometry N (relabelOperator α β h) (DatabaseRelabel.relabel α β I) =
      PolarEmbedding.isometry N h I := by
  rw [isometry_intertwines, DatabaseRelabel.operator_apply_relabel]

/-- The relabeled image has the same physical cancellation at every input. -/
theorem isometry_cancels_relabel (α β : Perm N) (x : Fin N)
    (h : EuclideanSpace ℂ (Perm N)) :
    CompressionCancellation.Cancels x
      (DatabaseRelabel.operator α β (PolarEmbedding.isometry N h)) := by
  rw [← isometry_intertwines]
  exact PolarEmbedding.isometry_cancels x _

end QuantumOracle.PolarRelabel
