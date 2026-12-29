import SweepBudget

/-! The five-state test uses only marks of the final row. Each letter
records a test at an odd site and another at the following even site. -/
namespace BCert.Sweep
abbrev Duo := Bool × Bool

/-- Two edges through a marked zero have exact cost x+y. Otherwise
the complement of equality is a lower bound. -/
def weight (z x y : Bool) :=
  if z then x.toNat + y.toNat else if x=y then 0 else 1

namespace Solo

/-- At a marked even site one needs either the fill or the old bit.
A marked odd zero between two fills is impossible. -/
def valid (a x y : Duo) : Prop :=
  (a.2 = true → y.1 = true ∨ y.2 = true) ∧
  (a.1 = true → x.1 = true → y.1 = true → False)

instance (a x y : Duo) : Decidable (valid a x y) := by unfold valid;infer_instance

abbrev State := Fin 5

def turn (s : State) (a : Duo) : State × ℕ :=
  match s.val with
  | 0 => if a.1 then (if a.2 then (3,0) else (2,0)) else (if a.2 then (1,0) else (0,0))
  | 1 => if a.1 then (if a.2 then (1,1) else (2,0)) else (if a.2 then (1,0) else (0,0))
  | 2 => if a.2 then (3,0) else (2,0)
  | 3 => if a.1 && a.2 then (4,1) else (if a.2 then (3,0) else (2,0))
  | _ => if a.1 then (if a.2 then (3,1) else (2,1)) else (4,0)

def bias (s : State) : ℕ :=
  match s.val with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 5
  | _ => 10

def credit (s : State) (x : Duo) : ℕ :=
  match s.val with
  | 0 => 0
  | 1 => if x.1 || x.2 then 0 else 3
  | 2 => x.2.toNat
  | 3 => if x.2 then 1 else if x.1 then 0 else 3
  | _ => (!x.2).toNat

def T : Rule Duo State := ⟨turn,bias⟩

theorem balance : T.Balance 11 2 10 := by
  constructor
  · decide +kernel
  · intro s
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.card_prod,
      Fintype.card_bool]
    revert s
    decide +kernel

/-- Executable trusted-kernel check, using an explicit four-letter table. -/
private def all : List Duo := [(false,false),(false,true),(true,false),(true,true)]

private theorem listed (x : Duo) : x ∈ all := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide

private def pass (s : State) (a x y : Duo) : Bool :=
  !decide (valid a x y) ||
    decide ((T.turn s a).2 + credit (T.turn s a).1 y ≤ credit s x + weight a.1 x.2 y.2)

private theorem table : ∀ s : State, all.all (fun a => all.all (fun x =>
    all.all (fun y => pass s a x y))) = true := by
  decide +kernel

theorem certified (s : State) (a x y : Duo) (ok : valid a x y) :
    (T.turn s a).2 + credit (T.turn s a).1 y ≤ credit s x + weight a.1 x.2 y.2 := by
  have row := List.all_eq_true.mp (table s) a (listed _)
  have col := List.all_eq_true.mp row x (listed _)
  have entry := List.all_eq_true.mp col y (listed _)
  simpa [pass,ok] using entry

theorem free (x : Duo) : credit 0 x=0 := rfl

#print axioms balance
#print axioms certified
end Solo
end BCert.Sweep
