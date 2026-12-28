import FixedFalls

/-!
After the last possible reset, a site can only lose its one.
When it needs its left neighbor, only the final request matters.
-/
namespace BCert.Second.Trace
open BCert.Window BCert.Window.Directed
open Classical
noncomputable section

variable {p : Field} {i x n r s T : Nat}

theorem empty_west (l : Laws p) (d : DLaw p) (hi : 6≤i) (hx : 2*i+4≤x)
    (ok : clear p i x) : ¬p.E i (x-1) := by
  have kill := ok.2
  unfold prev at kill
  split at kill
  · rename_i a
    have b := Classical.byContradiction fun no => ok.1 (.inr ⟨a,no⟩)
    have q := stop l (by omega) (by omega) kill
    have h := (double_gate l d (by omega) (by omega) a b).mpr q
    intro w
    have z := ((l.e (by omega) (by omega)).mp w).2.2.2
    rw [show x-1-1=x-2 by omega] at z
    exact z h
  exact stop l (by omega) (by omega) kill

theorem erosion (l : Laws p) (d : DLaw p) (hi : 6≤i) (hx : 2*i+4≤x)
    (b : ((x+i-1)/i)%2=0) (c : ((x+i-2)/i)%2=0)
    (no : ¬p.E (i-1) (x+i)) (ok : clear p i x) :
    p.E i (x+i) ↔ p.E i (x-i) ∧ (p.E (i-1) (x+i-1) ∨ p.E i (x+i-2)) := by
  have off := empty_west l d hi hx ok
  have rule := rawFlow l hi hx b c
  unfold zeroAt joinAt allowAt at rule
  constructor
  · intro h
    have v := (rule.mp h).2.1
    exact ⟨Classical.byContradiction (fun u => (gains l d hi hx h u).2 ok),
      v.imp_right (fun q => q.resolve_right off)⟩
  rintro ⟨old,g⟩
  exact rule.mpr ⟨no,g.imp_right Or.inl,.inr (.inr (.inl old))⟩

def wants (p : Field) (i r t : Nat) :=
  ¬p.E (i-1) (atX i (2*t) r-1)

theorem thin_step (l : Laws p) (d : DLaw p) (hi : 6≤i) (ht : 1≤T)
    (hr : 1≤r) (fit : 2*r<i) (lo : lastTime p i r T ≤ n) (up : n<T) :
    horizontal p i (n+1) r ↔ horizontal p i n r ∧
      (wants p i r (n+1) → horizontal p i (n+1) (r-1)) := by
  have h := (last_bounds p i r T ht).1
  have safe : ¬halt p i n r :=
    fun bad => (Nat.not_lt.mpr lo) (last_after (by omega) up bad)
  obtain ⟨hx,b,c⟩ := nextBand (t:=2*n) hi (by omega) (by omega) hr fit
  have q := erosion l d hi hx b c (fun z => safe (.inl z))
    (Classical.byContradiction fun z => safe (.inr z))
  have a : atX i (2*n+1) r+i=atX i (2*(n+1)) r := by
    rw [←jump,show 2*n+1+1=2*(n+1) by omega]
  have u : atX i (2*(n+1)) r-2=atX i (2*(n+1)) (r-1) := by unfold atX; omega
  rw [a,jump i (2*n) r,Nat.add_sub_cancel,u] at q
  unfold horizontal band wants
  rw [q]
  by_cases h : p.E (i-1) (atX i (2*(n+1)) r-1) <;> simp [h]

def request (p : Field) (i r b : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if b<t+1 ∧ wants p i r (t+1) then t+1 else request p i r b t

theorem requested {b : Nat} :
    request p i r b n = 0 ∨ (b < request p i r b n ∧ request p i r b n ≤ n ∧
      wants p i r (request p i r b n)) := by
  induction n with
  | zero => exact .inl rfl
  | succ t ih =>
    rw [request]
    split
    · rename_i h
      exact .inr ⟨h.1,Nat.le_refl _,h.2⟩
    exact ih.imp_right (fun h => ⟨h.1,Nat.le.step h.2.1,h.2.2⟩)

theorem single_request (l : Laws p) (d : DLaw p) (hi : 6≤i) (ht : 1≤T)
    (hr : 1≤r) (fit : 2*(r+1)<i)
    (ready : twoClock p i T (r+1) ≤ s) (lo : s≤n) (up : n≤T) :
    horizontal p i n (r+1) ↔ horizontal p i s (r+1) ∧
      (request p i (r+1) s n = 0 ∨ horizontal p i (request p i (r+1) s n) r) := by
  have a := (shift_bounds p i (r+1) T ht).1
  have b := left_shift p i T hr
  induction lo with
  | refl =>
    have z := requested (p:=p) (i:=i) (r:=r+1) (b:=s) (n:=s)
    rw [z.resolve_right (fun h => (Nat.not_lt.mpr h.2.1) h.1)]
    simp
  | @step t st ih =>
    have le : s≤t := st
    have old := ih (by omega : t ≤ T)
    have stage := thin_step (n:=t) l d hi ht (by omega) fit (by omega) up
    rw [Nat.add_sub_cancel] at stage
    refine stage.trans ?_
    refine (and_congr old Iff.rfl).trans ?_
    rw [request]
    by_cases take : wants p i (r+1) (t+1)
    · rw [if_pos ⟨by omega,take⟩]
      constructor
      · rintro ⟨⟨on,_⟩,next⟩
        exact ⟨on,.inr (next take)⟩
      rintro ⟨on,off|yes⟩
      · omega
      refine ⟨⟨on,?_⟩,fun _ => yes⟩
      rcases requested (p:=p) (i:=i) (r:=r+1) (b:=s) (n:=t) with h|⟨gt,small,_⟩
      · exact .inl h
      have f : retreat (horizontal p i) (lastTime p i r T) (t+1) r := by
        intro j low high
        exact (quiet_column l d hi ht hr (by omega)).1 j low (by omega)
      exact .inr (earlier f yes (by omega) (by omega))
    rw [if_neg (fun h => take h.2)]
    simp [take]

#print axioms empty_west
#print axioms erosion
#print axioms thin_step
#print axioms requested
#print axioms single_request
end
end BCert.Second.Trace
