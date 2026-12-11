import QuantumOracle.Statement.Soundness

/-!
# Inspecting the soundness statement

This file prints the proposition defined in `QuantumOracle.Statement.Soundness`.
To check the proof against this proposition, run `review/VerifyStatement.lean`.
-/

namespace QuantumOracle.StatementReview

/-- An alias for the proposition printed below. -/
abbrev Statement : Prop := SoundnessStatement

#check SoundnessStatement
#print SoundnessStatement

end QuantumOracle.StatementReview
