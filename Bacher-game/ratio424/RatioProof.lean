import RatioTable
namespace BCert.Ratio424

set_option maxHeartbeats 0

theorem verified : valid book cutoff = true := by native_decide

def start : List ℕ := [24,4,1]

def allowed (x : ℕ) : Prop :=
  x%96=2 ∨ x%48=32 ∨ (x≤528 ∧ (x%48=40 ∨ x%48=0))

instance (x : ℕ) : Decidable (allowed x) := by unfold allowed; infer_instance

def certified (x : ℕ) : Bool :=
  if x=0 ∨ x ∈ start then true
  else
    if allowed x then
      (x::start).sublists.all (fun t => decide (t=[]) || peek book t == some true)
    else
      (x::start).sublists.any (fun t => decide (t≠[]) && peek book t == some false)

def tail (x : ℕ) : Bool :=
  if allowed x then
    start.sublists.all (fun c => readAt book c x == some true)
  else
    start.sublists.any (fun c => readAt book c x == some false)

theorem initial : ((List.range cutoff).all certified) = true := by native_decide

theorem readyAll : (start.sublists.all fun c => ready book cutoff 110880 (c,0)) = true := by
  native_decide

theorem block : ((List.range' cutoff 110880).all tail) = true := by native_decide

#print axioms verified
#print axioms initial
#print axioms readyAll
#print axioms block
end BCert.Ratio424
