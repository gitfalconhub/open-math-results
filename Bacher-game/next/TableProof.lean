import Table
namespace BCert
set_option maxHeartbeats 0
theorem table_valid : valid table boundary = true := by native_decide
#print axioms table_valid
end BCert
