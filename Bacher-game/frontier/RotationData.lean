import RotationBook
import PairData

namespace BCert.LocalWindow

set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- The only new native decision. The row plan, construction, move
    checks and progression checker are the existing pair census.
    Width 75 means witness offsets 0 through 74 inclusive. -/
theorem rotation_data : ∃ old b, valid old 0=true ∧ check old b 82=true ∧
    rotationBook old b 82 75 plans=true := by
  exact ⟨Single.Build.box 82 82 0 82,
    Build.make (Single.Build.box 82 82 0 82) 82 plans,by native_decide⟩

#print axioms rotation_data
end BCert.LocalWindow
