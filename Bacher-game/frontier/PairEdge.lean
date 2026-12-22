import PairedRun

/-!
# The last simultaneous miss is one a-step beyond the last even hit

We use Sudharsan Rajendiran's multiset formulation of Roland Bacher's
MathOverflow 401753 and the recurrence `BCert.EvenRay.options`. The direct
move below uses the same subtraction as `ban` in RayGame.lean.
-/

namespace BCert.PairedMiss
open Multiset EvenRay
variable {L : Set Pos} {a c t E : ℕ}

private theorem forward_a (law : IsPSet L) (ha : 0<a) (ht : 0<t)
    (hit : triple L a c t) : ¬ triple L a c (t+a) := by
  have move : Move ((t+a) ::ₘ c ::ₘ a ::ₘ 0) (t ::ₘ c ::ₘ a ::ₘ 0) :=
    ⟨t+a,a,cons_le_cons _ (singleton_le.mpr (by simp)),ha,by omega,
      by rw [if_neg (show t+a≠a by omega),erase_cons_head,Nat.add_sub_cancel]⟩
  exact fun yes => (law _).mp yes _ move hit

/-- No parity hypothesis. Only the later of the two misses must lie above c,
    exactly the condition t>a. -/
theorem force (law : IsPSet L) (ha : 0<a) (hc : a<c) (ht : a<t)
    (left : ¬ triple L a c t) (right : ¬ triple L a c (t+(c-a))) :
    triple L a c (t-a) ∨ triple L a c (t+(c-a)-a) ∨
      triple L a c (t+c) := by
  by_cases first : triple L a c (t-a)
  · exact .inl first
  by_cases second : triple L a c (t+(c-a)-a)
  · exact .inr (.inl second)
  right
  right
  by_contra last
  have z : triple L a (c-a) (t+c) := by
    by_contra absent
    apply last
    apply (options law ha hc (by omega : c<t+c)).mpr
    rw [show t+c-a=t+(c-a) by omega,Nat.add_sub_cancel]
    exact ⟨absent,right,left⟩
  apply right
  apply (options law ha hc (by omega : c<t+(c-a))).mpr
  rw [show t+(c-a)-c=t-a by omega]
  refine ⟨?_,second,first⟩
  intro earlier
  have no := forward_a law ha (by omega : 0<t+(c-a)) earlier
  rw [show t+(c-a)+a=t+c by omega] at no
  exact no z

/-- A hit always creates a simultaneous miss, even if it is below c. -/
theorem creates (law : IsPSet L) (ha : 0<a) (hc : a<c) (ht : 0<t)
    (v : triple L a c t) :
    ¬ triple L a c (t+a) ∧ ¬ triple L a c (t+a+(c-a)) := by
  refine ⟨forward_a law ha ht v,?_⟩
  rw [show t+a+(c-a)=t+c by omega]
  intro h
  exact ((options law ha hc (by omega : c<t+c)).mp h).2.2 (by simpa using v)

/-- The bound E need not be attained. E=0 excludes all positive even hits. -/
def NoEvenAbove (L : Set Pos) (a c E : ℕ) : Prop :=
  ∀ n > E, n%2=0 → ¬ triple L a c n

def NoPairAbove (L : Set Pos) (a c T : ℕ) : Prop :=
  ∀ n > T, n%2=1 → triple L a c n ∨ triple L a c (n+(c-a))

/-- The two tail bounds are equivalent, including the case E=0. -/
theorem tail_iff (law : IsPSet L) (oa : a%2=1) (oc : c%2=1) (hc : a<c) (E : ℕ) :
    NoEvenAbove L a c E ↔ NoPairAbove L a c (E+a) := by
  constructor
  · intro h n hn on'
    by_cases f : triple L a c n
    · exact .inl f
    right
    by_contra g
    rcases force law (by omega) hc (by omega) f g with x|x|x
    · exact h _ (by omega) (by omega) x
    · exact h _ (by omega) (by omega) x
    exact h _ (by omega) (by omega) x
  intro h n hn en v
  have miss := creates law (by omega) hc (by omega) v
  exact (h (n+a) (by omega) (by omega)).elim miss.1 miss.2

def LastEven (L : Set Pos) (a c E : ℕ) : Prop :=
  E%2=0 ∧ triple L a c E ∧ NoEvenAbove L a c E

def LastPair (L : Set Pos) (a c T : ℕ) : Prop :=
  T%2=1 ∧ ¬ triple L a c T ∧ ¬ triple L a c (T+(c-a)) ∧
    NoPairAbove L a c T

/-- For positive E the last even hit is E iff the last paired odd miss
    starts at E+a. This asserts neither that a last hit exists nor that all
    earlier odd sites are hits. -/
theorem last_iff (law : IsPSet L) (oa : a%2=1) (oc : c%2=1) (hc : a<c) (he : 0<E) :
    LastEven L a c E ↔ LastPair L a c (E+a) := by
  have bounds := tail_iff law oa oc hc E
  constructor
  · rintro ⟨ev,v,h⟩
    have miss := creates law (by omega) hc he v
    exact ⟨by omega,miss.1,miss.2,bounds.mp h⟩
  rintro ⟨odd,f,g,h⟩
  have stop := bounds.mpr h
  refine ⟨by omega,?_,stop⟩
  rcases force law (by omega) hc (by omega) f g with x|x|x
  · simpa using x
  · exact (stop _ (by omega) (by omega) x).elim
  exact (stop _ (by omega) (by omega) x).elim

#print axioms force
#print axioms creates
#print axioms tail_iff
#print axioms last_iff
end BCert.PairedMiss
