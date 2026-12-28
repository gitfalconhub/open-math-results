import OneRequest

/-!
An interval of sites, determined by the preceding row, is read
at one time per site. Its conjunction is the exact answer.
The left endpoints move only to the right as the site increases.
-/
namespace BCert.Second.Trace
open BCert.Window BCert.Window.Directed
open Classical
noncomputable section

variable {p : Field} {i T r s n m q : Nat} {c : Nat → Nat}

def Ready (p : Field) (i T : Nat) (c : Nat → Nat) :=
  (∀ r, 1≤r → lastTime p i r T ≤ c r ∧ c r ≤ T) ∧
  (∀ r, 1≤r → c r ≤ c (r+1)+1) ∧
  (∀ q, c 1 < q → q ≤ T → ¬wants p i 1 q)

def front (p : Field) (i T : Nat) : Nat → Nat
  | 0 => 1
  | 1 => max (lastTime p i 1 T) (request p i 1 0 T)
  | r+2 => max (lastTime p i (r+2) T) (front p i T (r+1) - 1)

theorem front_next (p : Field) (i T j : Nat) : front p i T (j+2) =
    max (lastTime p i (j+2) T) (front p i T (j+1) - 1) := by rw [front]

theorem latest_request (low : s<q) (le : q≤n) (need : wants p i r q) :
    q ≤ request p i r s n := by
  induction n with
  | zero => omega
  | succ j ih =>
    rw [request]
    split
    · omega
    · rename_i no
      by_cases same : q=j+1
      · exact (no (by rwa [←same,and_iff_right low])).elim
      exact ih (by omega)

theorem req_mono (p : Field) (i r s : Nat) (le : n≤m) :
    request p i r s n ≤ request p i r s m := by
  rcases requested (p:=p) (i:=i) (r:=r) (b:=s) (n:=n) with a|⟨a,b,h⟩
  · omega
  exact latest_request a (Nat.le_trans b le) h

theorem front_bounds (p : Field) (i r : Nat) (ht : 1≤T) (hr : 1≤r) :
    lastTime p i r T ≤ front p i T r ∧ front p i T r ≤ T := by
  induction r with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      change lastTime p i 1 T ≤ front p i T 1 ∧ front p i T 1 ≤ T
      have a := last_bounds p i 1 T ht
      have w := requested (p:=p) (i:=i) (r:=1) (b:=0) (n:=T)
      rw [front]
      omega
    | succ j =>
      change lastTime p i (j+2) T ≤ front p i T (j+2) ∧ front p i T (j+2) ≤ T
      have a := last_bounds p i (j+2) T ht
      have q := ih (by omega)
      rw [front_next]
      omega

theorem front_ready (p : Field) (i : Nat) (ht : 1≤T) :
    Ready p i T (front p i T) := by
  refine ⟨fun r hr => front_bounds p i r ht hr,?_,?_⟩
  · intro r hr
    cases r with
    | zero => omega
    | succ j =>
      change front p i T (j+1) ≤ front p i T (j+2) + 1
      rw [front_next]
      omega
  intro q lo hi want
  rw [front] at lo
  have := latest_request (s:=0) (by omega) hi want
  omega

theorem ready_shift (ok : Ready p i T c) (hr : 1≤r) :
    twoClock p i T (r+1) ≤ c (r+1) := by
  have w := ok.2.1 r hr
  have u := (ok.1 r hr).1
  have v := (ok.1 (r+1) (by omega)).1
  rw [twoClock,if_pos (by omega : 1<r+1),Nat.add_sub_cancel]
  omega

theorem first_fixed (l : Laws p) (d : DLaw p) (hi : 6≤i) (ht : 1≤T)
    (ok : Ready p i T c) (lo : c 1≤n) (up : n≤T) :
    horizontal p i n 1 ↔ snapshot p i c 1 := by
  have a := (ok.1 1 (by decide)).1
  induction lo with
  | refl => exact Iff.rfl
  | @step t st ih =>
    have le : c 1≤t := st
    have no := ok.2.2 (t+1) (by omega) up
    have f := thin_step (n:=t) (r:=1) l d hi ht (by omega) (by omega) (by omega) up
    exact f.trans ((and_iff_left (fun h => (no h).elim)).trans (ih (by omega)))

/-- Walk left to the last site needed, with a possibly earlier deadline. -/
def beginAt (p : Field) (i : Nat) (c : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | 1, _ => 1
  | r+2, t =>
      let q := request p i (r+2) (c (r+2)) t
      if q=0 then r+2 else beginAt p i c (r+1) q

theorem begin_next (p : Field) (i : Nat) (c : Nat → Nat) (j n : Nat) :
    beginAt p i c (j+2) n =
    if request p i (j+2) (c (j+2)) n = 0 then j+2
    else beginAt p i c (j+1) (request p i (j+2) (c (j+2)) n) := by rw [beginAt]

theorem begin_bounds (p : Field) (i : Nat) (c : Nat → Nat) (hr : 1≤r) (n : Nat) :
    1≤beginAt p i c r n ∧ beginAt p i c r n ≤ r := by
  induction r generalizing n with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simp [beginAt]
    | succ j =>
      rw [begin_next]
      split
      · omega
      have q := ih (by omega) (request p i (j+2) (c (j+2)) n)
      omega

theorem begin_time (p : Field) (i : Nat) (c : Nat → Nat) (r : Nat) (le : n≤m) :
    beginAt p i c r m ≤ beginAt p i c r n := by
  induction r generalizing n m with
  | zero => simp [beginAt]
  | succ j ih =>
    cases j with
    | zero => simp [beginAt]
    | succ j =>
      have w := req_mono p i (j+2) (c (j+2)) le
      have h := ih w
      have b := begin_bounds p i c (r:=j+1) (by omega) (request p i (j+2) (c (j+2)) m)
      rw [begin_next,begin_next]
      split <;> split <;> omega

theorem begin_site (p : Field) (i : Nat) (c : Nat → Nat) (hr : 1≤r) (n : Nat) :
    beginAt p i c r n ≤ beginAt p i c (r+1) n := by
  cases r with
  | zero => omega
  | succ j =>
    have h := begin_bounds p i c (r:=j+1) (by omega) n
    rw [begin_next]
    split
    · omega
    apply begin_time
    rcases requested (p:=p) (i:=i) (r:=j+2) (b:=c (j+2)) (n:=n) with a|a
    · omega
    exact a.2.1

#print axioms front_ready
#print axioms first_fixed
#print axioms begin_bounds
#print axioms begin_time
#print axioms begin_site
end
end BCert.Second.Trace
