import VerifyBook

/- A partial periodic certificate for Bacher's game. Unknown entries stay
   unknown. The losing entries require every move to a certified winning
   entry. A winning entry only needs one move to a certified losing entry.
   The period need not be a period of any entire row. -/
namespace BCert.PartialCycle
open Multiset

structure Marks where
  yes : ℕ
  no : ℕ

abbrev Grid := Std.HashMap (List ℕ) Marks

def value (r : Marks) (p x : ℕ) : Option Bool :=
  if r.yes.testBit (x%p) then some true
  else if r.no.testBit (x%p) then some false else none

def lookup (g : Grid) (p : ℕ) (c : List ℕ) (x : ℕ) : Option Bool :=
  g[c]?.bind (fun r => value r p x)

def obey (v : Option Bool) (f : Bool → Bool) : Bool :=
  match v with
  | none => true
  | some u => f u

def replay (g : Grid) (p x : ℕ) (e : Edge) := lookup g p e.1 (x-e.2)

def accepts (b : Book) (g : Grid) (a p : ℕ) (c : List ℕ) (r : Marks) : Bool :=
  (c.all fun d => decide (0 < d ∧ d < a)) &&
  ((edges c).all fun e => decide (e.2 ≤ p)) &&
  ((List.range' a p).all fun x =>
    obey (value r p x) fun u => readAt b c x == some u) &&
  ((List.range' (a+p) p).all fun x =>
    obey (value r p x) fun u => verifies u (edges c) (replay g p x))

def checks (b : Book) (g : Grid) (a p : ℕ) : Bool :=
  decide (0 < a ∧ 0 < p) && g.toList.all (fun k => accepts b g a p k.1 k.2)

variable {b : Book} {g : Grid} {a p x B : ℕ} {c : List ℕ} {r : Marks} {v : Bool}

theorem shift (g : Grid) (c : List ℕ) (x p : ℕ) :
    lookup g p c (x+p) = lookup g p c x := by
  simp [lookup,value,Nat.add_mod_right]

private theorem translate (g : Grid) (c : List ℕ) (h : ∀ e ∈ edges c, e.2 ≤ p)
    (hp : p ≤ x) (v : Bool) :
    verifies v (edges c) (replay g p (x+p)) = verifies v (edges c) (replay g p x) := by
  have e : ∀ d ∈ edges c, replay g p (x+p) d = replay g p x d := by
    intro d hd
    have := h d hd
    unfold replay
    rw [show x+p-d.2=x-d.2+p by omega,shift]
  apply Bool.eq_iff_iff.mpr
  cases v <;> simp only [verifies,Bool.false_eq_true,if_false,if_true,
    List.all_eq_true,List.any_eq_true]
  · exact ⟨fun ⟨i,m,z⟩ => ⟨i,m,by rwa [e i m] at z⟩,
      fun ⟨i,m,z⟩ => ⟨i,m,by rwa [e i m]⟩⟩
  exact ⟨fun k i m => by rw [←e i m];exact k i m,fun k i m => by rw [e i m];exact k i m⟩

private theorem far (ok : accepts b g a p c r = true) (hp : 0 < p)
    (big : a+p ≤ x) (mark : value r p x = some v) :
    verifies v (edges c) (replay g p x) = true := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases small : x < a+p+p
    · have trial := ok.2 x (memRange big small)
      rwa [mark,obey] at trial
    let y := x-p
    have eq : x=y+p := by unfold y; omega
    rw [eq,translate g c ok.1.1.2 (by omega)]
    apply ih y (by omega) (by omega)
    rw [eq] at mark
    simpa only [value,Nat.add_mod_right] using mark

/-- Every specified value is correct at all heights from a onward. -/
theorem sound {L : Set Pos} (law : IsPSet L) (seed : valid b B = true)
    (ok : checks b g a p = true) (s : Pos) :
    ∀ (x : ℕ) (c : List ℕ) (u : Bool), (↑(x::c) : Pos) = s →
      a ≤ x → lookup g p c x = some u → (s ∈ L ↔ u=true) := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  induction s using WellFounded.induction (measure (fun q : Pos => q.sum)).wf with
  | h s ih =>
    rintro x c u rfl ge read
    unfold lookup at read
    cases hr : g[c]? with
    | none => simp [hr] at read
    | some r =>
      have mark : value r p x = some u := by simpa only [hr,Option.bind_some] using read
      have h := ok.2 (c,r) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hr)
      change accepts b g a p c r = true at h
      have f := h
      simp only [accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at f
      by_cases lo : x < a+p
      · have test := f.1.2 x (memRange ge lo)
        rw [mark,obey,beq_iff_eq] at test
        exact BCert.sound law seed _ _ _ _ rfl test
      have moves := edge_iff x c (fun i hi => (f.1.1.1 i hi).1)
        (fun i hi => lt_of_lt_of_le (f.1.1.1 i hi).2 ge) (lt_of_lt_of_le ok.1.1 ge)
      apply step law (edges c) (target x) (replay g p x) moves (far h ok.1.2 (by omega) mark)
      intro e he w hw
      have m := (moves _).mpr ⟨e,he,rfl⟩
      have := f.1.1.2 e he
      exact ih _ (decreases m) (x-e.2) e.1 w rfl (by omega) hw

#print axioms shift
#print axioms sound
end BCert.PartialCycle
