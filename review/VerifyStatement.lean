import QuantumOracle.Soundness

/-!
# Checking the proof against the statement

Lean checks the type of `QuantumOracle.soundness` against `SoundnessStatement`
and prints the axioms on which the proof depends.
-/

namespace QuantumOracle.StatementReview

/-- The public theorem has the type given in the statement module. -/
theorem verified : SoundnessStatement := QuantumOracle.soundness

#check QuantumOracle.soundness
#check verified
#print axioms QuantumOracle.soundness
#print axioms verified

end QuantumOracle.StatementReview
