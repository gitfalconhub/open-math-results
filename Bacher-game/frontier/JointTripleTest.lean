import JointData
namespace BCert.Seventy
open Packed
set_option maxHeartbeats 0

theorem two_blocks : ∃ g : Grid, misses g 120 2 [2,1] blockB = true :=
  ⟨Build.make 120 lastPlan, by native_decide⟩

theorem four_blocks : ∃ g : Grid, misses g 2400 48 [48,4,3] blockA = true :=
  ⟨Build.make 2400 testPlan, by native_decide⟩

#print axioms two_blocks
#print axioms four_blocks
end BCert.Seventy
