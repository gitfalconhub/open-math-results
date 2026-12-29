import PathSweep

/-! A step can pass either one edge or two edges. A single
word never has two consecutive rises or two consecutive drops. -/
namespace BCert.Paths
open BCert.Window (total)
noncomputable section

variable {f : Meter} {a n u : Nat} {c d : Nat → Nat} {b : Nat → Nat → Nat}

structure Board (f : Meter) (b : Nat → Nat → Nat) (u a n : Nat) : Prop where
  free : ∀ j r, 1 ≤ j → j < u → a ≤ r → r ≤ a+n → safe f j r
  flow : ∀ j r, 1 ≤ j → j < u → a ≤ r → r < a+n → step f j r
  cap : ∀ j r, 1 ≤ j → j ≤ u → a ≤ r → r < a+n → f.mass j r ≤ b j r
  pair : ∀ j r, 1 ≤ j → j ≤ u → a ≤ r → r+1 < a+n → f.mass j r + f.mass j (r+1) ≤ 1

theorem Board.shorten {m : Nat} (h : Board f b u a n) (le : m ≤ n) :
    Board f b u a m :=
  ⟨fun j r x y l g => h.free j r x y l (by omega),
   fun j r x y l g => h.flow j r x y l (by omega),
   fun j r x y l g => h.cap j r x y l (by omega),
   fun j r x y l g => h.pair j r x y l (by omega)⟩

def single (f : Meter) (b : Nat → Nat → Nat) (u r : Nat) (c : Nat → Nat) (t : Nat) :=
  c t + b t r + later f r t u

def double (f : Meter) (u r : Nat) (c : Nat → Nat) (t : Nat) :=
  c t + 1 + later f r t u + later f (r+1) t u

theorem one (h : Board f b u a (n+1)) (old : envelope f u a n c) :
    envelope f u a (n+1) (single f b u (a+n) c) := by
  intro t ht le
  have x := old t ht le
  have y := column le (fun j p q => h.flow j (a+n) (by omega) q (by omega) (by omega))
  have z := h.cap t (a+n) ht le (by omega) (by omega)
  rw [total,←Nat.add_assoc a n 1,single]
  omega

theorem two (h : Board f b u a (n+2)) (old : envelope f u a n c) :
    envelope f u a (n+2) (double f u (a+n) c) := by
  intro t ht le
  have x := old t ht le
  have y := column le (fun j p q => h.flow j (a+n) (by omega) q (by omega) (by omega))
  have w := column le (fun j p q => h.flow j (a+n+1) (by omega) q (by omega) (by omega))
  have z := h.pair t (a+n) ht le (by omega) (by omega)
  rw [total,total,show a+(n+2)=a+n+1+1 by omega,←Nat.add_assoc a n 1,double]
  omega

def table (f : Meter) (b : Nat → Nat → Nat) (u a : Nat) : Nat → Nat → Nat
  | 0 => vertical f a u
  | 1 => sweep f (a+1) u (single f b u a (vertical f a u))
  | n+2 => sweep f (a+(n+2)) u (fun t =>
      min (single f b u (a+(n+1)) (table f b u a (n+1)) t)
          (double f u (a+n) (table f b u a n) t))

theorem table_sound (h : Board f b u a n) :
    envelope f u a n (table f b u a n) := by
  suffices aux : ∀ s, s ≤ n → envelope f u a s (table f b u a s) from aux n (Nat.le_refl n)
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro le
    cases s with
    | zero => exact start f u a (fun j x y => h.free j a x y (by omega) (by omega))
    | succ m =>
      have last := ih m (by omega) (by omega)
      have h₁ := one (h.shorten (by omega : m+1 ≤ n)) last
      cases m with
      | zero =>
        rw [table]
        exact swept h₁ (fun j x y => h.free j _ x y (by omega) (by omega))
      | succ r =>
        have h₂ := two (h.shorten (by omega : r+2 ≤ n)) (ih r (by omega) (by omega))
        rw [table]
        refine swept ?_ (fun j x y => h.free j _ x y (by omega) (by omega))
        intro t ht hi
        have x := h₁ t ht hi
        have y := h₂ t ht hi
        simp only [show r+1+1=r+2 by omega] at x y ⊢
        omega

theorem result (h : Board f b u a n) (hu : 1 ≤ u) :
    total (f.mass u) a n ≤ table f b u a n u := by
  have x := table_sound h u hu (Nat.le_refl u)
  unfold level at x
  omega

#print axioms one
#print axioms two
#print axioms table_sound
#print axioms result

end
end BCert.Paths
