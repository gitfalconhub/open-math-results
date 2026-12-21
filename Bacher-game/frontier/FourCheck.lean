import FourData
namespace BCert.Four
set_option maxHeartbeats 0

/-- The generated table is certified against the multiset game. -/
theorem verified : valid book cutoff = true := by native_decide

def roots (b : ℕ) := (norm [4,b]).sublists

def exclude (b x : ℕ) : Bool :=
  (roots b).any (fun c => decide (c≠[]) && ready book cutoff 8 (c,0) &&
    readAt book c x == some false) || peek book [4,b] == some false

theorem exclusions : ((List.range 273).all (fun b =>
    if b%2=1 then (List.range' cutoff 8).all
      (fun x => decide (x%2=0) || exclude b x)
    else true)) = true := by native_decide

theorem first : (([273,4] : List ℕ).sublists.all fun c =>
    ready book cutoff 2184 (c,0) && readAt book c 13649 == some true &&
    (decide (c=[]) || peek book c == some true)) = true := by native_decide

#print axioms verified
#print axioms exclusions
#print axioms first
end BCert.Four
