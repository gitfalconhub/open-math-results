import Notch

/-!
Track the final 01 of a five-bit alternation. A mixed event can use
a reset on the preceding even sample, but on a regular interior
the reset has to end at the specified site.
-/
namespace BCert.Second.Trace

variable {p : Field} {i x : Nat}

structure Five (p : Field) (i x : Nat) : Prop where
  earlier : Notch p i (x-4)
  later : Notch p i x

structure Inside (i x : Nat) : Prop where
  h : 6≤i
  big : 2*i+10≤x
  odd : ((x-3)/i)%2=1
  gate1 : ((x+i-3)/i)%2=0
  gate2 : ((x+i-2)/i)%2=0
  gate3 : ((x-4+i-3)/i)%2=0
  gate4 : ((x-4+i-2)/i)%2=0

def inheritPair (p : Field) (i x : Nat) :=
  ¬p.E i (x-i-2) ∧ p.E i (x-i)

theorem rightThree (l : Laws p) (d : DLaw p) (q : Inside i x)
    (g : Notch p i x) (later : ¬p.E (i-1) (x+i-2))
    (off : ((x-3)/(i-1))%2=0)
    (a : ¬p.D (i-2) (x-1)) (b : ¬p.D (i-2) (x-3)) :
    inheritPair p i x := by
  have w := notch_lift l q.h (by have := q.big;omega) q.gate1 q.gate2 g later
  refine ⟨w.dark,w.oldOrMixed.resolve_right ?_⟩
  intro z
  have pos : 0<i-1 := by have := q.h;omega
  exact l.ban pos off (crossing l d q.h (by have := q.big;omega) q.odd w.mid z a b)

theorem pair_or_cross (l : Laws p) (d : DLaw p) (q : Inside i x)
    (g : Five p i x) (later : ¬p.E (i-1) (x+i-2))
    (earlier : ¬p.E (i-1) (x+i-6))
    (a : ¬p.D (i-2) (x-1)) (b : ¬p.D (i-2) (x-3))
    (c : ¬p.E (i-2) (x-3)) :
    inheritPair p i x ∨ (p.H i (x-1) ∧ p.H (i-1) (x-3) ∧
      p.E (i-1) (x-i-2) ∧ p.D (i-1) (x-2)) := by
  have big := q.big
  have w := notch_lift l q.h (by omega) q.gate1 q.gate2 g.later later
  rcases w.oldOrMixed with on|z
  · exact .inl ⟨w.dark,on⟩
  right
  have z' := crossing l d q.h (by omega) q.odd w.mid z a b
  have middle : ¬p.E (i-1) (x-4) :=
    (notch_lift l q.h (by omega) q.gate3 q.gate4 g.earlier
      (by rwa [show x-4+i-2=x+i-6 by omega])).north
  refine ⟨z,z',mixed_parent l q.h (by omega) z' middle c,?_⟩
  have hi := q.h
  have no := ((gate l (by omega) (by omega)).mp z).1.2
  apply Classical.byContradiction
  intro ne
  exact no (.inl ((d (by omega) (by omega)).mpr ⟨a,ne,fun h => no (.inr h)⟩))

theorem six_causes (l : Laws p) (d : DLaw p) (q : Inside i x)
    (g : Five p i x) (missing : ¬inheritPair p i x) :
    p.E (i-1) (x+i-2) ∨ p.E (i-1) (x+i-6) ∨
    p.D (i-2) (x-1) ∨ p.D (i-2) (x-3) ∨
    p.E (i-2) (x-3) ∨ p.E (i-1) (x-i-2) := by
  by_cases a : p.E (i-1) (x+i-2)
  · exact .inl a
  right
  by_cases b : p.E (i-1) (x+i-6)
  · exact .inl b
  right
  by_cases c : p.D (i-2) (x-1)
  · exact .inl c
  right
  by_cases u : p.D (i-2) (x-3)
  · exact .inl u
  right
  by_cases z : p.E (i-2) (x-3)
  · exact .inl z
  exact .inr (((pair_or_cross l d q g a b c u z).resolve_left missing).2.2.1)

theorem signed_cross (l : Laws p) (d : DLaw p) (q : Inside i x)
    (g : Five p i x) (later : ¬p.E (i-1) (x+i-2))
    (earlier : ¬p.E (i-1) (x+i-6))
    (a : ¬Z p (i-2) (x-1)) (b : ¬p.D (i-2) (x-3))
    (c : ¬p.E (i-2) (x-3)) (also : ((x-1)/(i-1))%2=1)
    (missing : ¬inheritPair p i x) :
    p.E (i-1) (x-i-2) ∧ ¬p.E (i-1) (x-i) := by
  have hi := q.h
  have big := q.big
  obtain ⟨h,_,yes,dm⟩ := (pair_or_cross l d q g later earlier
    (fun v => a (.inl v)) b c).resolve_left missing
  have north : p.E (i-1) (x-1) := by
    apply Classical.byContradiction
    intro ne
    apply ((gate l (by omega) (by omega)).mp h).1.2
    exact .inr ((gate l (by omega) (by omega)).mpr
      ⟨⟨also,a⟩,fun w => ((d (by omega) (by omega)).mp dm).2.2 w,ne⟩)
  have n := ((l.e (by omega) (by omega)).mp north).2.2.1
  rw [show x-1-(i-1)=x-i by omega] at n
  exact ⟨yes,n⟩

#print axioms rightThree
#print axioms pair_or_cross
#print axioms six_causes
#print axioms signed_cross
end BCert.Second.Trace
