import OddToggle
import DoublePeriod

/- Strict shift-two alternation is impossible once odd hits terminate for
   W(n) = P(a,d,n), provided a is odd, d>2a even, and (a,d) is losing.
   The last-hit argument does not assume an outcome for the preceding row. -/
namespace BCert.OddRow
open Multiset
open EvenRay (triple options)
open PairWindow (pair)

variable {L : Set Pos} {a d n t : ℕ}

private theorem last (law : IsPSet L) (ha : a%2=1) (ed : d%2=0)
    (big : 2*a<d) (high : a<t) (stop : Stop L a d t) (odd : t%2=1)
    (yes : triple L a d t) (md : d%4=2)
    (eq : ∀ r>t-a, ∀ q≥r, r%2=0 → q%4=r%4 → (triple L a d q ↔ triple L a d r)) :
    False := by
  have pa : 0<a := by omega
  have lt : a<d := by omega
  let c := d-a
  have hc : a<c := by unfold c; omega
  have cd : c+a=d := by unfold c; omega
  have mc : c%4=a%4 := by omega
  have no1 := excludeA law pa (by omega : 0<t) yes
  have no2 : ¬triple L a d (t-a) := by
    intro h
    have no := excludeA law pa (by omega : 0<t-a) h
    rw [Nat.sub_add_cancel high.le] at no
    exact no yes
  have no3 : ¬triple L a d (t+c) :=
    fun h => no1 ((eq (t+a) (by omega) (t+c) (by omega) (by omega) (by omega)).mp h)
  have u : triple L a c (t+c) := by
    by_contra bad
    apply no3
    rw [options law pa lt (by omega : d<t+c),show t+c-d=t-a by omega]
    exact ⟨bad,stop.2 _ (by omega) (by omega),no2⟩
  have nxt : triple L a d (t+c+c-a) := by
    by_contra bad
    apply stop.2 (t+c+c) (by omega) (by omega)
    rw [options law pa lt (by omega : d<t+c+c)]
    exact ⟨excludeD law (by omega : 0<c) (by omega) u,bad,
      stop.2 _ (by omega) (by omega)⟩
  exact no3 ((eq (t+c) (by omega) (t+c+c-a) (by omega) (by omega) (by omega)).mp nxt)

/-- If no odd hit lies above a, the two low tests 2a and d−2a rule
    out the only possible alternating pattern. -/
private theorem low (law : IsPSet L) (ha : a%2=1) (big : 2*a<d)
    (ok : pair d a ∈ L) (md : d%4=2)
    (flip : ∀ r>0, r%2=0 → (triple L a d (r+2) ↔ ¬triple L a d r))
    (eq : ∀ r>0, ∀ q≥r, r%2=0 → q%4=r%4 → (triple L a d q ↔ triple L a d r)) :
    False := by
  have pa : 0<a := by omega
  have z : 0<d-2*a := by omega
  have no : ¬triple L a d d := by
    intro yes
    apply (law _).mp yes _ _ ok
    exact ⟨d,d,cons_le_cons _ (singleton_le.mpr (by simp)),by omega,le_rfl,
      by rw [if_pos rfl,erase_cons_head]; rfl⟩
  have no2 : ¬triple L a d (2*a) :=
    fun h => no ((eq (2*a) (by omega) d (by omega) (by omega) (by omega)).mpr h)
  have yes : triple L a d (d-2*a) := by
    by_contra bad
    apply no
    exact (eq (d-2*a+2) (by omega) d (by omega) (by omega) (by omega)).mpr
      ((flip (d-2*a) z (by omega)).mpr bad)
  have valid : pair (d-2*a) a ∈ L := by
    have e := PairWindow.shift_pair law pa z 1
    rw [Nat.mul_one,Nat.sub_add_cancel big.le] at e
    exact e.mp ok
  have target : DoublePeriod.triple a (d-2*a) ∈ L := by
    by_contra bad
    have h := (DoublePeriod.triple_shift law pa z).mpr ⟨valid,bad⟩
    rw [Nat.sub_add_cancel big.le] at h
    apply no2
    unfold triple
    rw [cons_swap (2*a) d]
    exact h
  apply (law _).mp yes _ _ target
  change Move ((d-2*a) ::ₘ d ::ₘ a ::ₘ 0) ((d-2*a) ::ₘ (2*a) ::ₘ a ::ₘ 0)
  rw [cons_swap (d-2*a) d]
  refine ⟨d,d-2*a,cons_le_cons _ (singleton_le.mpr (by simp)),z,by omega,?_⟩
  rw [if_neg (by omega),erase_cons_head,show d-(d-2*a)=2*a by omega,cons_swap (d-2*a) (2*a)]

theorem adjacent (law : IsPSet L) (ha : a%2=1) (ed : d%2=0)
    (big : 2*a<d) (ok : pair d a ∈ L) (endOdd : ∃ t, Stop L a d t) (N : ℕ) :
    ∃ r≥N, r%2=0 ∧ triple L a d r ∧ triple L a d (r+2) := by
  classical
  let t := Nat.find endOdd
  have stop : Stop L a d t := Nat.find_spec endOdd
  have lo := stop.1
  by_contra! no
  obtain ⟨md,flip,eq⟩ := rigid (W:=triple L a d) (s:=t-a) (by omega : 0<d) ed
    (fun _ h e => toggle law ha ed big stop h e) no
  by_cases early : t=a
  · rw [early,Nat.sub_self] at flip eq
    exact low law ha big ok md flip eq
  have hit : t%2=1 ∧ triple L a d t := by
    by_contra bad
    have prev : Stop L a d (t-1) := by
      refine ⟨by omega,?_⟩
      intro i hi ei yes
      by_cases e : i=t
      · subst i; exact bad ⟨ei,yes⟩
      exact stop.2 i (by omega) ei yes
    have le : t≤t-1 := Nat.find_min' endOdd prev
    omega
  exact last law ha ed big (by omega) stop hit.1 hit.2 md eq

#print axioms adjacent
end BCert.OddRow
