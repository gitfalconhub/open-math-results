import GapChain

namespace BCert.GapCut
open Window Window.Runs Classical
noncomputable section

/-! Optimality in the relaxed counting problem. Both neighboring supplies,
when present, are allowed to pay. An actual move can have stricter conditions. -/
namespace Chain
variable {p : Chain} {keep : Word} {bill : Nat → Nat} {n j : Nat}

def allocation (p : Chain) (keep : Word) (bill : Nat → Nat) (n : Nat) :=
  (∀ a, a ≤ n → keep a → p.stock a) ∧
  ∀ a, a < n → bit (p.want a) + bit (keep (a+1)) ≤
    bit (p.stock (a+1)) + bit (keep a) + bill a

theorem feasible (p : Chain) (n : Nat) :
    p.allocation p.free (fun j => bit (p.extra j)) n := by
  constructor
  · rintro (_|a) _ z
    · exact z
    exact z.1
  · intro a _
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (p.local_count a))

theorem compare_step (ok : p.allocation keep bill n) (lt : j < n) :
    bit (p.extra j) + (bit (keep (j+1)) - bit (p.free (j+1))) ≤
    bill j + (bit (keep j) - bit (p.free j)) := by
  have avail := ok.1 (j+1) (by omega)
  have h := ok.2 j lt
  have g := p.local_count j
  by_cases a : p.want j
  · rw [show bit (p.unused j) = 0 by simp [bit,unused,a]] at g
    by_cases e : p.extra j
    · have z : ¬keep (j+1) := fun b => e.2.1 (avail b)
      rw [show bit (keep (j+1)) = 0 by simp [bit,z]] at h ⊢
      rw [show bit (p.free (j+1)) = 0 by simp [bit,free,e.2.1]] at g
      omega
    rw [show bit (p.extra j) = 0 by simp [bit,e]]
    omega
  have e : bit (p.extra j) = 0 := by simp [bit,extra,a]
  have l : bit (keep (j+1)) ≤ bit (p.free (j+1)) := by
    by_cases k : keep (j+1)
    · have s := avail k
      simp [bit,free,s,a,k]
    simp [bit,k]
  omega

theorem optimal (ok : p.allocation keep bill n) :
    total (fun j => bit (p.extra j)) 0 n + (bit (keep n) - bit (p.free n)) ≤
      total bill 0 n := by
  suffices ∀ m, m ≤ n → total (fun j => bit (p.extra j)) 0 m +
      (bit (keep m) - bit (p.free m)) ≤ total bill 0 m from this n (by omega)
  intro m
  induction m with
  | zero =>
    intro h
    by_cases k : keep 0
    · simp [total,bit,free,k,ok.1 0 h k]
    simp [total,bit,free,k]
  | succ m ih =>
    intro h
    specialize ih (by omega)
    have c := compare_step ok (show m<n by omega)
    simp only [total,Nat.zero_add]
    omega

#print axioms feasible
#print axioms optimal
end Chain
end
end BCert.GapCut
