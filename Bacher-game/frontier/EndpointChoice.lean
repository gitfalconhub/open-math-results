import PackingSharp

/-!
If an endpoint output is zero, choose the outermost possible zero
in its input interval. Setting that input to zero cannot change
any other output inside the window. Either charge an endpoint or
make this choice. There are at most four pairs of choices.
-/
namespace BCert.Window.Packing
open Runs
open Classical
noncomputable section

def Hole (B : Nat → Nat) (L : Word) (a j : Nat) :=
  B a ≤ j ∧ j ≤ a ∧ ¬L j

def First (B : Nat → Nat) (L : Word) (a : Nat) : Option Nat → Prop
  | none => True
  | some j => Hole B L a j ∧ ∀ x, Hole B L a x → j≤x

def Last (B : Nat → Nat) (L : Word) (b : Nat) : Option Nat → Prop
  | none => True
  | some j => Hole B L b j ∧ ∀ x, Hole B L b x → x≤j

def cutOut (U : Word) (l r : Option Nat) : Word :=
  fun i => U i ∧ l ≠ some i ∧ r ≠ some i

def penalty : Option Nat → Nat
  | none => 1
  | some _ => 0

variable {B : Nat → Nat} {L U z : Word} {a b n : Nat} {l r : Option Nat}

theorem least_hole {P : Word} {s : Nat} (ok : P s) :
    ∃ t, P t ∧ ∀ v, P v → t≤v := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases good : ∀ v, P v → s≤v
    · exact ⟨s,ok,good⟩
    apply Classical.byContradiction
    intro no
    apply good
    intro v hv
    exact Nat.le_of_not_gt fun less => no (ih v less hv)

theorem greatest_hole {P : Word} {s : Nat} (ok : P s) (bd : ∀ i, P i → i ≤ b) :
    ∃ t, P t ∧ ∀ v, P v → v≤t := by
  obtain ⟨m,⟨t,yes,eq⟩,first⟩ := least_hole
    (P:=fun j => ∃ i, P i ∧ b-i=j) (s:=b-s) ⟨s,ok,rfl⟩
  refine ⟨t,yes,?_⟩
  intro v hv
  have h := first (b-v) ⟨v,hv,rfl⟩
  have u := bd v hv
  have w := bd t yes
  omega

theorem pick_first (h : Limits L U z) (B : Nat → Nat) (a : Nat) :
    ∃ l, First B L a l ∧ penalty l = bit (reads B z a) ∧
      ∀ i, a≤i → reads B z i → ∀ j, B i≤j → j≤i → l ≠ some j := by
  by_cases on : reads B z a
  · exact ⟨none,True.intro,by simp [penalty,bit,on],by simp⟩
  have gap : ∃ j, B a≤j ∧ j≤a ∧ ¬z j := by
    apply Classical.byContradiction
    intro no
    exact on (fun j lo hi => Classical.byContradiction fun miss => no ⟨j,lo,hi,miss⟩)
  obtain ⟨v,lo,hi,dark⟩ := gap
  have missing : Hole B L a v := ⟨lo,hi,fun live => dark (h.low v live)⟩
  obtain ⟨j,bad,first⟩ := least_hole missing
  have early := first v missing
  refine ⟨some j,⟨bad,first⟩,by simp [penalty,bit,on],?_⟩
  intro i ge yes x left _ eq
  have e : j=x := Option.some.inj eq
  exact dark (yes v (by omega) (by omega))

theorem pick_last (h : Limits L U z) (B : Nat → Nat) (b : Nat)
    (mono : ∀ i, a≤i → i≤b → B i≤B b) :
    ∃ r, Last B L b r ∧ penalty r = bit (reads B z b) ∧
      ∀ i, a≤i → i≤b → reads B z i → ∀ j, B i≤j → j≤i → r ≠ some j := by
  by_cases on : reads B z b
  · exact ⟨none,True.intro,by simp [penalty,bit,on],by simp⟩
  have gap : ∃ j, B b≤j ∧ j≤b ∧ ¬z j := by
    apply Classical.byContradiction
    intro no
    exact on (fun j lo hi => Classical.byContradiction fun miss => no ⟨j,lo,hi,miss⟩)
  obtain ⟨v,lo,hi,dark⟩ := gap
  have missing : Hole B L b v := ⟨lo,hi,fun live => dark (h.low v live)⟩
  obtain ⟨j,bad,last⟩ := greatest_hole missing (fun i ok => ok.2.1)
  have late := last v missing
  refine ⟨some j,⟨bad,last⟩,by simp [penalty,bit,on],?_⟩
  intro i ge le yes x _ right eq
  have e : j=x := Option.some.inj eq
  have w := mono i ge le
  exact dark (yes v (by omega) (by omega))

theorem allows_low (fl : First B L a l) (fr : Last B L b r) {i : Nat} (yes : L i) :
    l ≠ some i ∧ r ≠ some i := by
  constructor
  · intro eq
    rw [eq,First] at fl
    exact fl.1.2.2 yes
  intro eq
  rw [eq,Last] at fr
  exact fr.1.2.2 yes

theorem endpoint_cost (fl : First B L a l) (fr : Last B L b r)
    (h : Limits L (cutOut U l r) z) :
    bit (reads B z a) ≤ penalty l ∧ bit (reads B z b) ≤ penalty r := by
  constructor
  · cases l with
    | none => rw [penalty,bit];split <;> omega
    | some j =>
      rw [First] at fl
      have off : ¬reads B z a := fun q =>
        (h.high j (q j fl.1.1 fl.1.2.1)).2.1 rfl
      simp [penalty,bit,off]
  cases r with
  | none => rw [penalty,bit];split <;> omega
  | some j =>
    rw [Last] at fr
    have off : ¬reads B z b := fun q =>
      (h.high j (q j fr.1.1 fr.1.2.1)).2.2 rfl
    simp [penalty,bit,off]

#print axioms pick_first
#print axioms pick_last
#print axioms allows_low
#print axioms endpoint_cost
end
end BCert.Window.Packing
