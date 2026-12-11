import QuantumOracle.Statement.Soundness
import QuantumOracle.Proof.ImprovedSoundness

/-!
# Soundness of the compressed permutation oracle

Import this module to use `QuantumOracle.soundness`. Its statement and model
definitions can be read separately in `QuantumOracle.Statement.Soundness`.
-/

namespace QuantumOracle

/-- Theorem 1 of the paper. See `SoundnessStatement` for the query model and bounds. -/
theorem soundness : SoundnessStatement := @ImprovedSoundness.soundness

end QuantumOracle
