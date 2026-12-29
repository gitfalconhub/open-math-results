import OpenCharge

namespace BCert.OpenGaps
open Window Window.Runs Second GapCut Classical
noncomputable section

/-! Count the shifts including both clipped endpoints. -/
variable {p : Field} {r a n : Nat}

def remains (p : Field) (r x : Nat) := bit (still p r x)
def signal (p : Field) (r x : Nat) := bit (above p r x)

theorem current (l : Laws p) (hr : 2 ≤ r) (ha : 2*r < a) (n : Nat) :
    total (count (p.E r)) a n + bit (back p r (a+n)) + bit (forth p r (a-1)) ≤
    total (remains p r) a n + total (pulses (p.H r)) a n +
      bit (back p r a) + bit (forth p r (a+n-1)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h := charge l hr (show 2*r<a+n by omega)
    unfold remains at *
    rw [←Nat.add_assoc, Nat.add_sub_cancel, total,total,total]
    omega

theorem local_bounds (l : Laws p) (hr : 2 ≤ r) (ha : 2*r < a) (n : Nat) :
    total (count (p.E r)) a (n+1) ≤
      total (remains p r) a (n+1) + total (pulses (p.H r)) (a-1) (n+3) := by
  have first : bit (back p r a) ≤ pulses (p.H r) (a-1) := by
    by_cases h : back p r a
    · obtain ⟨v,t⟩ := back_rise l hr (by omega) h
      have ch : strike (p.H r) (a-1) := fun z => v (z.mpr t)
      simp [bit,h,pulses,ch]
    simp [bit,h]
  have last : bit (forth p r (a+n)) ≤ pulses (p.H r) (a+n+1) := by
    by_cases h : forth p r (a+n)
    · obtain ⟨v,t⟩ := forth_fall l hr (by omega) h
      have ch : strike (p.H r) (a+n+1) := fun z => t (z.mp v)
      simp [bit,h,pulses,ch]
    simp [bit,h]
  have win := current l hr ha (n+1)
  rw [show a+(n+1)-1=a+n by omega] at win
  have mid := move_sum (pulses (p.H r)) (a-1) (n+1)
  rw [Nat.sub_add_cancel (by omega)] at mid
  have ext : total (pulses (p.H r)) (a-1) (n+3) =
      total (pulses (p.H r)) (a-1) (n+1) +
        pulses (p.H r) (a-1+(n+1)) + pulses (p.H r) (a+n+1) := by
    rw [total,total,show a-1+(n+2)=a+n+1 by omega]
  omega

theorem separated (v c : Word) (a n : Nat)
    (sep : ∀ i j, i < j → j ≤ n → v (a+i) → v (a+j) →
        ∃ u, i ≤ u ∧ u < j ∧ c (a+u)) :
    total (fun e => bit (v e)) a (n+1) ≤ total (fun e => bit (c e)) a n + 1 := by
  let N := fun t => total (fun e => bit (v e)) a (t+1)
  let M := fun t => total (fun e => bit (c e)) a t
  have broad : ∀ j, j ≤ n → N j ≤ M j ∨
      ∃ i, i ≤ j ∧ v (a+i) ∧ N j ≤ M i + 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      by_cases e : v a
      · exact .inr ⟨0,by omega,e,by simp [N,M,total,bit,e]⟩
      exact .inl (by simp [N,M,total,bit,e])
    | succ j ih =>
      intro le
      have step : N (j+1) = N j + bit (v (a+(j+1))) := rfl
      have inc : M j ≤ M (j+1) := mono (by omega)
      specialize ih (by omega)
      by_cases t : v (a+(j+1))
      · rw [show bit (v (a+(j+1)))=1 by simp [bit,t]] at step
        refine .inr ⟨j+1,by omega,t,?_⟩
        rcases ih with ok | ⟨i,lo,old,h⟩
        · omega
        obtain ⟨u,l0,h0,y⟩ := sep i (j+1) (by omega) le old t
        have small : M i ≤ M u := mono l0
        have big : M (u+1) ≤ M (j+1) := mono (by omega)
        have amount : M (u+1)=M u+1 := by
          dsimp only [M]
          rw [total,show bit (c (a+u))=1 by simp [bit,y]]
        omega
      rw [show bit (v (a+(j+1)))=0 by simp [bit,t]] at step
      rcases ih with ok | ⟨i,lo,old,h⟩
      · exact .inl (by omega)
      exact .inr ⟨i,by omega,old,by omega⟩
  change N n ≤ M n + 1
  rcases broad n (by omega) with ok|⟨i,h,_,u⟩
  · omega
  have inc : M i ≤ M n := mono h
  omega

#print axioms local_bounds
#print axioms separated
end
end BCert.OpenGaps
