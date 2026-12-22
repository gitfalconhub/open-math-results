import JointData
namespace BCert.Seventy
open Packed
set_option maxHeartbeats 0

theorem pair_table : ∃ g : Grid, pairCheck g 3360 70 = true :=
  ⟨Build.make 3360 pairPlan, by native_decide⟩

#print axioms pair_table
end BCert.Seventy
