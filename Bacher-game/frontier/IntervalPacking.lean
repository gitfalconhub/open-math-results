import IntervalExact

/-!
A greedy upper bound for arbitrary partial information on the input
to an interval conjunction. A candidate interval must not contain a
forced zero. A gap needs a site not forced to be one.
-/
namespace BCert.Window.Packing
open BCert.Second.Trace Runs
open Classical
noncomputable section

def reads (B : Nat → Nat) (z : Word) : Word := fun r => stretch z (B r) r

structure Limits (L U z : Word) : Prop where
  low : ∀ i, L i → z i
  high : ∀ i, z i → U i

structure State where
  size : Nat
  last : Nat

def Accept (B : Nat → Nat) (L U : Word) (s : State) (r : Nat) :=
  reads B U r ∧ (s.size=0 ∨ ∃ j, s.last<j ∧ j<B r ∧ ¬L j)

def extend (B : Nat → Nat) (L U : Word) (s : State) (r : Nat) :=
  if Accept B L U s r then State.mk (s.size+1) r else s

def pack (B : Nat → Nat) (L U : Word) (a : Nat) : Nat → State
  | 0 => ⟨0,0⟩
  | n+1 => extend B L U (pack B L U a n) (a+n)

variable {B : Nat → Nat} {L U z : Word} {a n i j : Nat} {s : State}

theorem size_mono (B : Nat → Nat) (L U : Word) (s : State) (i : Nat) :
    s.size ≤ (extend B L U s i).size := by
  unfold extend
  split <;> simp

theorem last_small (B : Nat → Nat) (L U : Word) (a n : Nat) :
    (pack B L U a n).last ≤ a+n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,extend]
    split
    · exact Nat.le_succ _
    omega

theorem last_site (B : Nat → Nat) (L U : Word) (a n : Nat) :
    (pack B L U a (n+1)).last ≤ a+n := by
  rw [pack,extend]
  split
  · exact Nat.le_refl _
  exact last_small _ _ _ _ _

theorem old_fall (mono : B i≤B (i+1)) (left : reads B z i)
    (right : ¬reads B z (i+1)) : ¬z (i+1) := by
  intro yes
  apply right
  intro j lo hi
  by_cases eq : j=i+1
  · rwa [eq]
  exact left j (by omega) (by omega)

def Keeps (B : Nat → Nat) (z : Word) (s : State) (a n : Nat) :=
  runCount (reads B z) a n ≤ s.size ∧
  (runCount (reads B z) a n = s.size → ¬reads B z (a+n) →
    s.size=0 ∨ ∃ j, s.last<j ∧ j≤a+n ∧ ¬z j)

theorem first (h : Limits L U z) (a : Nat) (B : Nat → Nat) :
    Keeps B z (pack B L U a 1) a 0 := by
  have possible : reads B z a → reads B U a := fun on i lo hi => h.high _ (on _ lo hi)
  by_cases yes : reads B z a
  · simp [Keeps,pack,extend,Accept,possible yes,runCount,total,bit,yes]
  simp only [Keeps,runCount,bit,if_neg yes,total,Nat.add_zero,Nat.zero_le,true_and]
  intro eq _
  exact .inl eq.symm

theorem progress (h : Limits L U z) (mono : B (a+n)≤B (a+n+1))
    (prev : Keeps B z s a n) (last : s.last≤a+n) :
    Keeps B z (extend B L U s (a+n+1)) a (n+1) := by
  have step : runCount (reads B z) a (n+1) =
      runCount (reads B z) a n + rising (reads B z) (a+n) := by
    simp only [runCount,total,Nat.add_assoc]
  have fire (eq : runCount (reads B z) a n=s.size)
      (off : ¬reads B z (a+n)) (on : reads B z (a+n+1)) :
      Accept B L U s (a+n+1) := by
    refine ⟨fun _ lo hi => h.high _ (on _ lo hi),?_⟩
    rcases prev.2 eq off with q|⟨j,gt,le,dark⟩
    · exact .inl q
    exact .inr ⟨j,gt,Nat.lt_of_not_ge (fun e => dark (on j e (by omega))),
      fun b => dark (h.low j b)⟩
  have old := prev.1
  have more := size_mono B L U s (a+n+1)
  unfold Keeps
  rw [step,←Nat.add_assoc a n 1]
  by_cases on : reads B z (a+n+1)
  · refine ⟨?_,fun _ off => (off on).elim⟩
    by_cases off : reads B z (a+n)
    · simp [rising,bit,off,Nat.le_trans old more]
    rw [rising,bit,if_pos ⟨off,on⟩]
    by_cases eq : runCount (reads B z) a n=s.size
    · rw [extend,if_pos (fire eq off on),eq]
      exact Nat.le_refl _
    omega
  rw [rising,bit,if_neg (fun h => on h.2),Nat.add_zero]
  refine ⟨Nat.le_trans old more,?_⟩
  intro eq _
  have same : extend B L U s (a+n+1) = s := by
    unfold extend at eq ⊢
    split at eq
    · simp only at eq
      omega
    · rename_i no
      rw [if_neg no]
  rw [same] at eq ⊢
  by_cases yes : reads B z (a+n)
  · exact .inr ⟨a+n+1,by omega,Nat.le_refl _,old_fall mono yes on⟩
  rcases prev.2 eq yes with empty|⟨j,gt,le,dark⟩
  · exact .inl empty
  exact .inr ⟨j,gt,by omega,dark⟩

theorem bound (h : Limits L U z) (mono : ∀ i, a≤i → i<a+n → B i≤B (i+1)) :
    runCount (reads B z) a n ≤ (pack B L U a (n+1)).size := by
  suffices Keeps B z (pack B L U a (n+1)) a n from this.1
  induction n with
  | zero => exact first h a B
  | succ n ih =>
    rw [pack,←Nat.add_assoc a n 1]
    exact progress h (mono _ (by omega) (by omega))
      (ih (fun i lo hi => mono i lo (by omega))) (last_site _ _ _ _ _)

#print axioms old_fall
#print axioms progress
#print axioms bound
end
end BCert.Window.Packing
