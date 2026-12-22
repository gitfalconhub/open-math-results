import SeventyData

/- Numerical checks are kept separate from the soundness theorems. -/
namespace BCert.Seventy
open PartialCycle
set_option maxHeartbeats 0

def seed : List ℕ := [24,4,3]
def short : List (List ℕ) := [[],[24],[4],[24,4],[3],[24,3],[4,3]]

def report (f : List ℕ → Option Bool) (cs : List (List ℕ)) (ok : Bool) : Bool :=
  if ok then cs.all (fun c => f c == some true)
  else cs.any (fun c => f c == some false)

def before (x : ℕ) : Bool :=
  let f := fun c => readAt baseRows c x
  report f short (decide (x%48=0)) && report f seed.sublists (decide (x%48=0))

def after (r : ℕ) : Bool :=
  let f := fun c => lookup stableRows 48 c r
  report f short (decide (r=0)) && report f seed.sublists false

theorem base_ok : valid baseRows 0 = true := by native_decide
theorem tail_ok : checks baseRows stableRows 3408 48 = true := by native_decide
theorem early_ok : (List.range' 25 (3408-25)).all before = true := by native_decide
theorem late_ok : (List.range 48).all after = true := by native_decide
theorem replies : readAt baseRows seed 3405 = some true ∧
    lookup stableRows 48 seed 24 = some true := by native_decide

#print axioms base_ok
#print axioms tail_ok
#print axioms early_ok
#print axioms late_ok
#print axioms replies
end BCert.Seventy
