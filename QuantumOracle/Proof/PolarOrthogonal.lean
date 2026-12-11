import QuantumOracle.Proof.PolarDegree

/-!
# Database sizes excluded by knowledge orthogonality

A coefficient of the polar embedding depends only on the input projection of the
corresponding degree. Orthogonality to a knowledge level thus forces the coefficients at
or below that level to vanish.
-/

noncomputable section

namespace QuantumOracle.PolarOrthogonal

open PermutationExtensions HarmonicLayers

attribute [local irreducible] HarmonicLayers.H KnowledgeSpace.K

theorem isometry_apply_projection (N : ℕ) (h : EuclideanSpace ℂ (Perm N))
    (I : Database N) :
    PolarEmbedding.isometry N ((H N I.size).starProjection h) I =
      PolarEmbedding.isometry N h I := by
  have heq := LinearMap.congr_fun (PolarDegree.isometry_intertwines_projection I.size_le) h
  have hc := congrArg (fun v : EuclideanSpace ℂ (Database N) => v I) heq
  change PolarEmbedding.isometry N ((H N I.size).starProjection h) I =
    DatabaseDegree.project N I.size (PolarEmbedding.isometry N h) I at hc
  simpa only [DatabaseDegree.project_apply, if_pos rfl, ite_true] using hc

/-- A coefficient at size s vanishes on the orthogonal complement of K_s. -/
theorem isometry_apply_eq_zero_of_orthogonal_size {N : ℕ}
    (h : EuclideanSpace ℂ (Perm N)) (I : Database N)
    (hh : h ∈ (KnowledgeSpace.K N I.size)ᗮ) : PolarEmbedding.isometry N h I = 0 := by
  have hp : (H N I.size).starProjection h = 0 :=
    (H N I.size).starProjection_apply_eq_zero_iff.mpr
      (Submodule.orthogonal_le (H_le_K N I.size) hh)
  rw [← isometry_apply_projection N h I, hp, map_zero]
  rfl

/-- Orthogonality to a knowledge level gives a lower bound on database size. -/
theorem isometry_apply_eq_zero_of_orthogonal_K {N s : ℕ} (hs : s ≤ N)
    (h : EuclideanSpace ℂ (Perm N)) (hh : h ∈ (KnowledgeSpace.K N s)ᗮ)
    (I : Database N) (hI : I.size ≤ s) : PolarEmbedding.isometry N h I = 0 := by
  apply isometry_apply_eq_zero_of_orthogonal_size
  exact Submodule.orthogonal_le (KnowledgeSpace.mono hI hs) hh

/-- If a vector in the polar image is supported on one database size, its preimage has
the corresponding harmonic degree. -/
theorem isometry_mem_exactLevel_iff {N t : ℕ} (h : EuclideanSpace ℂ (Perm N)) :
    PolarEmbedding.isometry N h ∈ DatabaseDegree.exactLevel N t ↔ h ∈ H N t := by
  constructor
  · intro hh
    by_cases ht : t ≤ N
    · apply (H N t).starProjection_eq_self_iff.mp
      apply (PolarEmbedding.isometry N).injective
      have heq := LinearMap.congr_fun (PolarDegree.isometry_intertwines_projection ht) h
      change PolarEmbedding.isometry N ((H N t).starProjection h) =
        DatabaseDegree.project N t (PolarEmbedding.isometry N h) at heq
      rw [(DatabaseDegree.project_eq_self_iff N t _).mpr hh] at heq
      exact heq
    · have hw : PolarEmbedding.isometry N h = 0 := by
        ext I
        exact hh I (by have hI := I.size_le; omega)
      have hz : h = 0 := (PolarEmbedding.isometry N).injective (by simpa using hw)
      rw [hz]
      exact (H N t).zero_mem
  · exact PolarDegree.isometry_mem_exactLevel

end QuantumOracle.PolarOrthogonal
