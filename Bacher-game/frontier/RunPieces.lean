import RunPrices
import RunOverlay

/-! Count actual starts, without treating an initial piece of a run
as a fresh start. The interval is [a,a+n), with n sites. -/
namespace BCert.Advance.Fast
open BCert.Window BCert.Window.Runs
variable {a b n j s t r u : Nat} {v w : Word}


noncomputable def many (v : Word) (a n : Nat) := total (fun i => bit (v i)) a n
def newAt (v : Word) : Word := fun i => v i ∧ ¬v (i-1)

theorem manyStep (v : Word) (a n : Nat) :
    many v a (n+1)=many v a n+bit (v (a+n)) := by unfold many;rw [total]

theorem manySplit (v : Word) (a : Nat) (le : j≤n) :
    many v a n=many v a j+many v (a+j) (n-j) := splitCost le

theorem lastSeen (someMark : 0<many v a n) :
    ∃ t, a≤t ∧ t<a+n ∧ v t ∧ many v a n=many v a (t-a)+1 := by
  induction n with
  | zero => simp [many,total] at someMark
  | succ n ih =>
    rw [manyStep] at someMark ⊢
    by_cases hit : v (a+n)
    · exact ⟨a+n,by omega,by omega,hit,by simp [bit,hit]⟩
    have z : bit (v (a+n))=0 := by simp [bit,hit]
    obtain ⟨r,l,h,o,e⟩ := ih (by omega)
    exact ⟨r,l,by omega,o,by omega⟩

theorem firstSeen (someMark : ∃ r, a≤r ∧ r<a+n ∧ v r) :
    ∃ t, a≤t ∧ t<a+n ∧ v t ∧ ∀ r, a≤r → r<t → ¬v r := by
  induction n with
  | zero => obtain ⟨r,l,h,_⟩ := someMark;omega
  | succ n ih =>
    by_cases prev : ∃ r, a≤r ∧ r<a+n ∧ v r
    · obtain ⟨t,x,y,z,u⟩ := ih prev
      exact ⟨t,x,by omega,z,u⟩
    obtain ⟨r,l,h,u⟩ := someMark
    exact ⟨r,l,h,u,fun j x y p => prev ⟨j,x,by omega,p⟩⟩

theorem startsRun (v : Word) (a n : Nat) :
    many (newAt v) (a+1) n = total (rising v) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [manyStep,ih,total,show a+1+n=a+n+1 by omega]
    simp only [newAt,rising,Nat.add_sub_cancel,And.comm]

theorem startsLe (v : Word) (a n : Nat) :
    many (newAt v) a (n+1) ≤ runCount v a n := by
  rw [manySplit _ _ (by omega : 1≤n+1),Nat.add_sub_cancel,startsRun]
  have h : bit (newAt v a) ≤ bit (v a) := by
    by_cases x : v a <;> by_cases y : v (a-1) <;> simp [newAt,bit,x,y]
  simpa only [many,total,Nat.add_zero,Nat.zero_add,runCount] using
    Nat.add_le_add_right h (total (rising v) a n)

theorem countFrom (v : Word) (le : 5≤n) :
    runCount v 1 n = runCount v 1 4 + many (newAt v) 6 (n-4) := by
  unfold runCount
  rw [splitCost (by omega : 4≤n)]
  rw [show 6=1+4+1 by rfl,startsRun,Nat.add_assoc]

theorem shortFive (h : newAt v 5 → ¬v 3) : runCount v 1 4≤2 := by
  by_cases p : v 1 <;> by_cases q : v 2 <;> by_cases r : v 3 <;>
    by_cases s : v 4 <;> by_cases t : v 5 <;>
      simp_all [newAt,runCount,total,rising,bit]

#print axioms lastSeen
#print axioms firstSeen
#print axioms startsRun
#print axioms startsLe
#print axioms countFrom
#print axioms shortFive
end BCert.Advance.Fast
