import GraphTable

namespace BCert.Ratio424
set_option maxHeartbeats 0

theorem graph_valid : valid graphBook 0 = true := by native_decide

def triple (i j k : ℕ) : List ℕ := [48*k,48*j,48*i,24,4,1]

def obstruction (i j k : ℕ) : Bool :=
  if 0<i ∧ i<j ∧ j<k then
    (triple i j k).sublists.any (fun t => decide (t≠[]) && peek graphBook t == some false)
  else true

theorem graph_check :
    ((List.range 12).all (fun i => (List.range 12).all
      (fun j => (List.range 12).all (obstruction i j)))) = true := by native_decide

#print axioms graph_valid
#print axioms graph_check
end BCert.Ratio424
