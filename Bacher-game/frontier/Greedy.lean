import Selector

/-!
The explicit selector is greedy. Its excess over any other accepted
sequence is at most one and disappears with the same initial value.
-/
namespace BCert.Second
open BCert.Window
open Classical
noncomputable section

def Allowed (p : Field) (i : Nat) (w : Word) (b n : Nat) :=
  ∀ r, r < n → Accept p i w (b+2*r)

variable {p : Field} {i b j k n : Nat} {w : Word}

theorem follows (h : Accept p i w j) :
    (w j → w (j+2) → selector p i (j+2)) ∧
    (¬w j → ¬w (j+2) → ¬selector p i (j+2)) := by
  constructor
  · intro a b
    rcases h.2 a b with north|⟨s,t⟩
    · exact .inl north
    right
    rw [Nat.add_sub_cancel]
    exact ⟨s,fun h => t h.1⟩
  intro a b z
  obtain ⟨off,shut⟩ := h.1 a b
  exact shut (z.resolve_left off).1

theorem compare_bits {a b c d : Prop}
    (same : (c → d → b) ∧ (¬c → ¬d → ¬b)) :
    diff a b + diff b d ≤ diff c d + diff a c := by
  by_cases x : a <;> by_cases y : b <;> by_cases u : c <;> by_cases v : d <;>
    simp_all [diff]

/-- Optimal for a fixed starting value whenever the selector is accepted. -/
theorem greedy (h : Allowed p i w b n) :
    strides (selector p i) b n + diff (selector p i (b+2*n)) (w (b+2*n)) ≤
      strides w b n + diff (selector p i b) (w b) := by
  induction n with
  | zero => simp [strides,total]
  | succ n ih =>
    have prev := ih fun r hr => h r (by omega)
    have one := compare_bits (a := selector p i (b+2*n)) (follows (h n (by omega)))
    unfold strides at *
    rw [total,total,Nat.zero_add,show b+2*(n+1)=b+2*n+2 by omega]
    unfold jump at prev ⊢
    omega

theorem chosen (d : DLaw p) (hi : 4≤i) (hb : 2*i≤b) (n : Nat) :
    Allowed p i (selector p i) b n :=
  fun _ _ => selector_valid d hi (by omega)

theorem select_strip (l : Laws p) (hi : 2≤i) (hb : i<b)
    (h : Allowed p i w b n) :
    strides (p.E i) b n + tag p i w b ≤
      strides (p.E i) (b-i) n + strides w b n + tag p i w (b+2*n) := by
  induction n with
  | zero => simp [strides,total]
  | succ n ih =>
    have prev := ih fun r hr => h r (by omega)
    have one := selector_step l hi (by omega) (h n (by omega))
    have e : jump (lag p i) (b+2*n) = jump (p.E i) (b-i+2*n) := by
      unfold jump lag
      rw [show b+2*n-i=b-i+2*n by omega, show b+2*n+2-i=b-i+2*n+2 by omega]
    rw [e] at one
    unfold strides at *
    rw [total,total,total,Nat.zero_add,show b+2*(n+1)=b+2*n+2 by omega]
    omega

theorem select_cancel (l : Laws p) (hk : 1≤k) (hb : 2*k<b)
    (h : Allowed p (2*k) w b n) :
    strides (p.E (2*k)) (b-2*k+2*n) k + tag p (2*k) w b ≤
      strides (p.E (2*k)) (b-2*k) k + strides w b n + tag p (2*k) w (b+2*n) := by
  have cut := select_strip l (by omega) hb h
  have beg := strides_add (p.E (2*k)) (b-2*k) k n
  have last := strides_add (p.E (2*k)) (b-2*k) n k
  rw [Nat.sub_add_cancel (by omega : 2*k≤b),Nat.add_comm k n] at beg
  omega

theorem greedy_bound (l : Laws p) (d : DLaw p) (hk : 2≤k) (hb : 4*k≤b) (n : Nat) :
    strides (p.E (2*k)) (b-2*k+2*n) k ≤
      strides (p.E (2*k)) (b-2*k) k + strides (selector p (2*k)) b n + 1 := by
  have h := select_cancel l (by omega : 1≤k) (by omega : 2*k<b)
    (chosen d (by omega) (by omega) n)
  have t : tag p (2*k) (selector p (2*k)) (b+2*n) ≤ 1 := phase_le _ _ _
  omega

#print axioms greedy
#print axioms chosen
#print axioms select_strip
#print axioms select_cancel
#print axioms greedy_bound
end
end BCert.Second
