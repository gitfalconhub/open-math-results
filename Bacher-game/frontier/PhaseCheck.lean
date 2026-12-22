import PhaseData

namespace BCert.Phase

set_option maxHeartbeats 0

theorem ready2 : Ready 2 :=
  ⟨49,96,proposed 2 144,grid2, by native_decide⟩

#print axioms ready2

theorem ready3 : Ready 3 :=
  ⟨73,288,proposed 3 360,grid3, by native_decide⟩

#print axioms ready3

theorem ready4 : Ready 4 :=
  ⟨97,1152,proposed 4 1248,grid4, by native_decide⟩

#print axioms ready4

end BCert.Phase
