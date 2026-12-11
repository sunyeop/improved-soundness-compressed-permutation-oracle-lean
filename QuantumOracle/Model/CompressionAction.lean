import QuantumOracle.Model.Compression

/-!
# Compression on database basis states

Embedding each local swap in the database Hilbert space gives the action of `pC_x` on a base
state and on the uniform superposition of its extensions.
-/

noncomputable section

namespace QuantumOracle.Compression

open CompressionIndex
open scoped BigOperators InnerProductSpace

variable {N : ℕ}

private theorem sum_apply {ι α : Type*} [Fintype ι] [Fintype α]
    (v : ι → EuclideanSpace ℂ α) (a : α) : (∑ i, v i) a = ∑ i, v i a :=
  map_sum (PiLp.projₗ 2 (𝕜 := ℂ) (fun _ : α => ℂ) a) v Finset.univ

/-- Embed a compression block in the database Hilbert space. -/
def embedBlock (x : Fin N) (J : Base x)
    (v : EuclideanSpace ℂ (Option (Fresh J.val))) : State N := by
  classical
  exact (reindex x).symm
    ((LinearIsometryEquiv.piLpCurry ℂ 2 (fun _ _ => ℂ)).symm
      (WithLp.toLp 2 (Pi.single J v)))

@[simp] theorem coordinates_embedBlock_self (x : Fin N) (J : Base x)
    (v : EuclideanSpace ℂ (Option (Fresh J.val))) :
    coordinates x (embedBlock x J v) J = v := by
  classical
  unfold coordinates embedBlock
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext o
  simp [BlockOperator.restrict, Sigma.uncurry]

@[simp] theorem coordinates_embedBlock_other (x : Fin N) (J K : Base x)
    (v : EuclideanSpace ℂ (Option (Fresh J.val))) (h : K ≠ J) :
    coordinates x (embedBlock x J v) K = 0 := by
  classical
  unfold coordinates embedBlock
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext o
  simp [BlockOperator.restrict, Sigma.uncurry, Pi.single_eq_of_ne h]

/-- Two database vectors are equal if they agree in each compression block. -/
theorem state_ext_coordinates (x : Fin N) {ψ φ : State N}
    (h : ∀ J, coordinates x ψ J = coordinates x φ J) : ψ = φ := by
  ext I
  obtain ⟨⟨J, o⟩, rfl⟩ := decode_surjective x I
  exact congrArg (fun v : EuclideanSpace ℂ (Option (Fresh J.val)) => v o) (h J)

/-- Compressing after embedding a block agrees with embedding after its local swap. -/
theorem pC_embedBlock (x : Fin N) (J : Base x)
    (v : EuclideanSpace ℂ (Option (Fresh J.val))) :
    pC x (embedBlock x J v) =
      embedBlock x J (CompressionBlock.compression (Fresh J.val) v) := by
  classical
  apply state_ext_coordinates x
  intro K
  by_cases h : K = J
  · subst K
    simp
  · simp [coordinates_embedBlock_other, h]

/-- A database basis vector. -/
def ket (I : Database N) : State N := by
  classical
  exact EuclideanSpace.single I 1

theorem embedBlock_single (x : Fin N) (J : Base x)
    (o : Option (Fresh J.val)) (a : ℂ) :
    embedBlock x J (EuclideanSpace.single o a) =
      EuclideanSpace.single (decode x ⟨J, o⟩) a := by
  classical
  apply state_ext_coordinates x
  intro K
  by_cases h : K = J
  · subst K
    rw [coordinates_embedBlock_self]
    ext p
    simp [(decode_injective x).eq_iff]
  · rw [coordinates_embedBlock_other x J K _ h]
    ext p
    have hdecode : decode x ⟨K, p⟩ ≠ decode x ⟨J, o⟩ := by
      intro heq
      exact h (congrArg Sigma.fst (decode_injective x heq))
    simp [hdecode]

@[simp] theorem embedBlock_empty (x : Fin N) (J : Base x) :
    embedBlock x J (UniformState.emptyKet (Fresh J.val)) = ket J.val := by
  have hlocal : UniformState.emptyKet (Fresh J.val) = EuclideanSpace.single none 1 := by
    ext o
    cases o <;> simp
  rw [hlocal, embedBlock_single]
  ext I
  simp [ket]

@[simp] theorem coordinates_sum {ι : Type*} [Fintype ι]
    (x : Fin N) (v : ι → State N) (J : Base x) :
    coordinates x (∑ i, v i) J = ∑ i, coordinates x (v i) J := by
  ext o
  simp [sum_apply]

theorem embedBlock_sum {ι : Type*} [Fintype ι] (x : Fin N) (J : Base x)
    (v : ι → EuclideanSpace ℂ (Option (Fresh J.val))) :
    embedBlock x J (∑ i, v i) = ∑ i, embedBlock x J (v i) := by
  classical
  apply state_ext_coordinates x
  intro K
  by_cases h : K = J
  · subst K
    simp
  · simp [coordinates_embedBlock_other, h]

/-- The uniform superposition of fresh extensions of `J` at `x` . -/
def plusState (x : Fin N) (J : Base x) : State N :=
  embedBlock x J (UniformState.extensionUniform (Fresh J.val))

/-- Express the uniform extension state in database coordinates. -/
theorem plusState_eq_sum (x : Fin N) (J : Base x) :
    plusState x J = ∑ y : Fresh J.val,
      EuclideanSpace.single (J.val.set x y.val) (UniformState.amplitude (Fresh J.val) : ℂ) := by
  have hlocal : UniformState.extensionUniform (Fresh J.val) =
      ∑ y : Fresh J.val, EuclideanSpace.single (some y)
        (UniformState.amplitude (Fresh J.val) : ℂ) := by
    ext o
    cases o <;> simp [sum_apply]
  unfold plusState
  rw [hlocal, embedBlock_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact embedBlock_single x J (some y) _

/-- Expand the uniform extension state as a normalized sum of basis vectors. -/
theorem plusState_eq_smul_sum (x : Fin N) (J : Base x) :
    plusState x J = (UniformState.amplitude (Fresh J.val) : ℂ) •
      ∑ y : Fresh J.val, ket (J.val.set x y.val) := by
  classical
  rw [plusState_eq_sum]
  ext I
  simp only [PiLp.smul_apply, sum_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp [ket, mul_ite]

/-- There are `N - |J|` fresh outputs in the normalization factor. -/
theorem plusState_eq_manuscript (x : Fin N) (J : Base x) :
    plusState x J = ((Real.sqrt ((N - J.val.size : ℕ) : ℝ))⁻¹ : ℂ) •
      ∑ y : Fresh J.val, ket (J.val.set x y.val) := by
  rw [plusState_eq_smul_sum, UniformState.amplitude, card_fresh]
  simp only [Complex.ofReal_inv]

/-- Compression sends the base state `|J⟩` to the uniform extension state. -/
@[simp] theorem pC_ket_base (x : Fin N) (J : Base x) :
    pC x (ket J.val) = plusState x J := by
  letI := fresh_nonempty J
  rw [← embedBlock_empty x J, pC_embedBlock, CompressionBlock.compression_empty]
  rfl

/-- Compression sends the uniform extension state back to `|J⟩` . -/
@[simp] theorem pC_plusState (x : Fin N) (J : Base x) :
    pC x (plusState x J) = ket J.val := by
  rw [← pC_ket_base x J, pC_involutive]

@[simp] theorem plusState_norm (x : Fin N) (J : Base x) : ‖plusState x J‖ = 1 := by
  rw [← pC_ket_base x J, (pC x).norm_map]
  simp [ket]

/-- Compression fixes the embedded orthogonal complement of the two exchanged states. -/
theorem pC_embedBlock_fixed (x : Fin N) (J : Base x)
    (v : EuclideanSpace ℂ (Option (Fresh J.val)))
    (he : ⟪UniformState.emptyKet (Fresh J.val), v⟫_ℂ = 0)
    (hu : ⟪UniformState.extensionUniform (Fresh J.val), v⟫_ℂ = 0) :
    pC x (embedBlock x J v) = embedBlock x J v := by
  rw [pC_embedBlock, CompressionBlock.compression_fixed _ _ he hu]

end QuantumOracle.Compression

