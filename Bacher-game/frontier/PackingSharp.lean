import IntervalPacking

/-!
The greedy packing number is attained by a completion. The bits
already used before a new selection never have to be changed.
The completion need not be realized by a play of the game.
-/
namespace BCert.Window.Packing
open Runs Directed
open Classical
noncomputable section

variable {B : Nat → Nat} {L U z f g : Word} {a n i j m : Nat} {s : State}

theorem count_drop (f : Word) (a n : Nat) :
    runCount f a n = drops f a n + bit (f (a+n)) := by
  have h := count_eq f a n
  have e := drop_formula f a n
  omega

theorem count_mono (f : Word) (a : Nat) (le : i≤j) :
    runCount f a i ≤ runCount f a j := Nat.add_le_add_left (Window.mono le) _

theorem add_one (le : i≤j) (off : ¬f (a+i)) (on : f (a+j)) :
    runCount f a i + 1 ≤ runCount f a j := by
  have h : drops f a i ≤ drops f a j := Window.mono le
  rw [count_drop,count_drop,bit,if_neg off,bit,if_pos on]
  omega

theorem same_count (q : ∀ r, a≤r → r≤a+n → (f r ↔ g r)) :
    runCount f a n = runCount g a n := by
  induction n with
  | zero => simp [runCount,total,q a (by omega) (by omega)]
  | succ n ih =>
    have h := ih (fun r l u => q _ l (by omega))
    have e : rising f (a+n)=rising g (a+n) := by
      unfold rising
      rw [q (a+n) (by omega) (by omega),q (a+n+1) (by omega) (by omega)]
    unfold runCount at h ⊢
    rw [total,total,e,← Nat.add_assoc,←Nat.add_assoc,h]

def Attained (B : Nat → Nat) (L U : Word) (a : Nat) (s : State) :=
  s.size = 0 ∨ (a≤s.last ∧ ∃ z, Limits L U z ∧ s.size ≤ runCount (reads B z) a (s.last-a))

theorem new_choice (lu : ∀ i, L i → U i) (h : Attained B L U a s)
    (ready : Accept B L U s (a+n)) (inside : ∀ r, a≤r → r≤a+n → B r ≤ r) :
    Attained B L U a ⟨s.size+1,a+n⟩ := by
  have bt := inside (a+n) (by omega) (by omega)
  right
  change a≤a+n ∧ ∃ z, Limits L U z ∧ s.size+1 ≤ runCount (reads B z) a (a+n-a)
  rw [Nat.add_sub_cancel_left]
  refine ⟨by omega,?_⟩
  by_cases empty : s.size=0
  · refine ⟨U,⟨lu,fun _ => id⟩,?_⟩
    rw [empty,count_drop,bit,if_pos ready.1]
    omega
  obtain ⟨low,z,sound,old⟩ := h.resolve_left empty
  obtain ⟨t,gt,lt,spare⟩ := ready.2.resolve_left empty
  let y : Word := fun r => if r≤s.last then z r else U r ∧ r≠t
  have valid : Limits L U y := by
    constructor
    · intro r l
      unfold y
      split
      · exact sound.low r l
      exact ⟨lu r l,fun eq => spare (eq ▸ l)⟩
    intro r v
    unfold y at v
    split at v
    · exact sound.high r v
    exact v.1
  have same : runCount (reads B z) a (s.last-a) = runCount (reads B y) a (s.last-a) := by
    apply same_count
    intro r _ top
    constructor
    · intro yes j lo up
      rw [show y j = z j from if_pos (by omega : j≤s.last)]
      exact yes j lo up
    intro yes j lo up
    have live := yes j lo up
    rw [show y j = z j from if_pos (by omega : j≤s.last)] at live
    exact live
  have rise : reads B y (a+n) := by
    intro r le high
    unfold y
    rw [if_neg (by omega : ¬r≤s.last)]
    exact ⟨ready.1 r le high,by omega⟩
  refine ⟨y,valid,?_⟩
  rw [same] at old
  have le := count_mono (reads B y) a (by omega : s.last-a≤t-a)
  by_cases good : B t ≤ t
  · have dark : ¬reads B y (a+(t-a)) := by
      rw [Nat.add_sub_of_le (by omega : a≤t)]
      intro yes
      have q := yes t good (Nat.le_refl _)
      simp [y,show ¬t≤s.last by omega] at q
    have next := add_one (by omega : t-a≤n) dark rise
    omega
  exact (good (inside t (by omega) (by omega))).elim

theorem greedy_witness (lu : ∀ i, L i → U i)
    (bt : ∀ r, a≤r → r<a+n → B r ≤ r) : Attained B L U a (pack B L U a n) := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    have prev := ih (fun r lo hi => bt r lo (by omega))
    rw [pack,extend]
    split
    · rename_i yes
      exact new_choice lu prev yes (fun r lo hi => bt r lo (by omega))
    exact prev

theorem sharp (lu : ∀ i, L i → U i)
    (mono : ∀ i, a≤i → i<a+n → B i≤B (i+1))
    (bt : ∀ r, a≤r → r≤a+n → B r ≤ r) :
    ∃ z, Limits L U z ∧ runCount (reads B z) a n = (pack B L U a (n+1)).size := by
  have chosen := greedy_witness lu (a:=a) (B:=B) (n:=n+1) (fun r lo hi => bt r lo (by omega))
  rcases chosen with empty|⟨_,z,good,ach⟩
  · have q : Limits L U U := ⟨lu,fun _ => id⟩
    exact ⟨U,q,Nat.le_antisymm (bound q mono) (by omega)⟩
  have le := last_site B L U a n
  exact ⟨z,good,Nat.le_antisymm (bound good mono)
    (Nat.le_trans ach (count_mono _ _ (by omega)))⟩

#print axioms count_drop
#print axioms same_count
#print axioms greedy_witness
#print axioms sharp
end
end BCert.Window.Packing
