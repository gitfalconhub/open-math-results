import ReadInterval

/-!
Exact reduction to the conjunction over a sliding interval.
The interval geometry comes from the preceding row. Bit values
are read only on a single cut in the target row.
-/
namespace BCert.Second.Trace
open BCert.Window BCert.Window.Directed
open Classical
noncomputable section

def stretch (z : Word) (b r : Nat) := ∀ j, b≤j → j≤r → z j

variable {p : Field} {i T r t : Nat} {c : Nat → Nat}

theorem exact_interval (l : Laws p) (d : DLaw p) (hi : 6≤i) (ht : 1≤T)
    (ok : Ready p i T c) (hr : 1≤r) (fit : 2*r<i)
    (lo : c r≤t) (up : t≤T) :
    horizontal p i t r ↔ stretch (snapshot p i c) (beginAt p i c r t) r := by
  induction r generalizing t with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      rw [beginAt,first_fixed l d hi ht ok lo up]
      exact ⟨fun q k low high => by rwa [show k=1 by omega],
        fun q => q 1 (by omega) (by omega)⟩
    | succ j =>
      have b := single_request (r:=j+1) l d hi ht (by omega) fit
        (ready_shift ok (by omega)) lo up
      rw [begin_next]
      refine b.trans ?_
      rcases requested (p:=p) (i:=i) (r:=j+2) (b:=c (j+2)) (n:=t) with a|⟨a,b,_⟩
      · rw [if_pos a]
        constructor
        · intro h k low high
          rw [show k=j+2 by omega]
          exact h.1
        exact fun h => ⟨h _ (Nat.le_refl _) (Nat.le_refl _),.inl a⟩
      have e : 0<request p i (j+2) (c (j+2)) t := by omega
      rw [if_neg (Nat.ne_of_gt e)]
      have first := ok.2.1 (j+1) (by omega)
      have gt : c (j+1) ≤ request p i (j+2) (c (j+2)) t := by
        change c (j+1) ≤ c (j+2)+1 at first
        omega
      have old := ih (by omega) (by omega) gt (Nat.le_trans b up)
      have range := begin_bounds p i c (r:=j+1) (by omega) (request p i (j+2) (c (j+2)) t)
      constructor
      · rintro ⟨z,h⟩ k low high
        by_cases last : k=j+2
        · rw [last]
          exact z
        exact old.mp (h.resolve_left (Nat.ne_of_gt e)) k low (by omega)
      intro all
      exact ⟨all _ (by omega) (Nat.le_refl _),.inr (old.mpr
        (fun k low high => all k low (by omega)))⟩

/-- Two output ones fill the whole gap if the right interval reaches
the successor of the earlier one. -/
theorem fill_gap {F A : Word} {B : Nat → Nat} {a b j : Nat}
    (read : ∀ r, a≤r → r≤b → (F r ↔ stretch A (B r) r))
    (lo : a≤j) (hi : j≤b) (order : B a≤B j)
    (join : B b ≤ a+1) (left : F a) (right : F b) : F j := by
  refine (read j lo hi).mpr ?_
  intro x lower upper
  by_cases test : x≤a
  · exact (read a (by omega) (by omega)).mp left x (by omega) test
  exact (read b (by omega) (by omega)).mp right x (by omega) (by omega)

theorem begin_le (p : Field) (i : Nat) (c : Nat → Nat) {a b : Nat}
    (lo : 1≤a) (le : a≤b) (t : Nat) :
    beginAt p i c a t ≤ beginAt p i c b t := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j step ih =>
    exact Nat.le_trans ih (begin_site p i c (Nat.le_trans lo step) t)

theorem hole_barrier (l : Laws p) (d : DLaw p) (hi : 6≤i) (ht : 1≤T)
    (ok : Ready p i T c) {a j b : Nat} (ha : 1≤a) (fit : 2*b<i)
    (lo : a≤j) (up : j≤b) (left : horizontal p i T a)
    (off : ¬horizontal p i T j) (right : horizontal p i T b) :
    a+1 < beginAt p i c b T := by
  have read (r : Nat) (u : a≤r) (v : r≤b) :=
    exact_interval (r:=r) l d hi ht ok (by omega) (by omega)
      (ok.1 r (by omega)).2 (Nat.le_refl _)
  exact Nat.lt_of_not_ge fun touch =>
    off (fill_gap read lo up (begin_le p i c ha lo T) touch left right)

theorem singleton_test (l : Laws p) (d : DLaw p) (hi : 6≤i) (ht : 1≤T)
    (ok : Ready p i T c) (hr : 1≤r) (fit : 2*(r+2)<i)
    (left : horizontal p i T r) (off : ¬horizontal p i T (r+1))
    (right : horizontal p i T (r+2)) :
    beginAt p i c (r+2) T = r+2 ∧ request p i (r+2) (c (r+2)) T = 0 := by
  have h := hole_barrier l d hi ht ok hr fit (by omega) (by omega) left off right
  have bound := begin_bounds p i c (r:=r+2) (by omega) T
  have eq : beginAt p i c (r+2) T=r+2 := by omega
  refine ⟨eq,?_⟩
  rcases r with _|j
  · omega
  rw [begin_next] at eq
  split at eq
  · assumption
  have b := begin_bounds p i c (r:=j+1+1) (by omega) (request p i (j+1+2) (c (j+1+2)) T)
  omega

#print axioms exact_interval
#print axioms fill_gap
#print axioms begin_le
#print axioms hole_barrier
#print axioms singleton_test
end
end BCert.Second.Trace
