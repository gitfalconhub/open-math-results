import PairEdgeRun

/-! Symmetric form of the simultaneous-miss implication. The equal-heap
    case uses the legal moves of `WordMoves` as in `BCert.EvenRay.options`,
    with the equal-heap deletion rather than a third subtraction. -/

namespace BCert.PairedMiss
open Multiset EvenRay
variable {L : Set Pos} {a c x : ℕ}

private theorem equal_options (law : IsPSet L) (ha : 0<a) (hx : 0<x) :
    triple L a a (x+a) ↔ ¬ triple L a a x ∧ PairWindow.pair (x+a) a ∉ L := by
  have pp : ∀ u ∈ [x+a,a,a], 0<u := by simp; omega
  have e : children [x+a,a,a] = [[x,a,a],[x,a,a],[x+a,a]] := by
    simp [children,picks,play,show x ≠ 0 by omega]
  have H := law (↑[x+a,a,a])
  simp only [move_iff _ pp,e,List.mem_cons,List.not_mem_nil,or_false] at H
  change (↑[x+a,a,a] : Pos) ∈ L ↔ _
  rw [H]
  constructor
  · intro q
    exact ⟨fun h => q _ ⟨_,.inl rfl,rfl⟩ h,
      fun h => q _ ⟨_,.inr (.inr rfl),rfl⟩ h⟩
  · rintro ⟨f,g⟩ _ ⟨u,du,rfl⟩
    rcases du with rfl|rfl|rfl
    · exact f
    · exact f
    exact g

private theorem swap (L : Set Pos) (a c n : ℕ) : triple L a c n ↔ triple L c a n := by
  unfold triple
  rw [cons_swap c a]

/-- If both forward shifts fail then a hit must occur at the base,
    the absolute difference shift, or the sum shift. The anchors need
    neither be ordered nor distinct. All three arguments may be small. -/
theorem symmetric (law : IsPSet L) (ha : 0<a) (hc : 0<c) (hx : 0<x)
    (left : ¬ triple L a c (x+a)) (right : ¬ triple L a c (x+c)) :
    triple L a c x ∨ triple L a c (x+((c-a)+(a-c))) ∨ triple L a c (x+a+c) := by
  rcases lt_trichotomy a c with lt | eq | gt
  · have f := force law ha lt (by omega) left (by
      rw [show x+a+(c-a)=x+c by omega]
      exact right)
    rw [Nat.add_sub_cancel,show x+a+(c-a)-a=x+((c-a)+(a-c)) by omega] at f
    exact f
  · subst c
    by_cases v : triple L a a x
    · exact .inl v
    have p : PairWindow.pair (x+a) a ∈ L := by
      by_contra np
      exact left ((equal_options law ha hx).mpr ⟨v,np⟩)
    exact .inr (.inr ((equal_options law ha (by omega : 0<x+a)).mpr
      ⟨left,fun h => (PairWindow.subtract law (x+a) a (by omega) ha).mp h p⟩))
  rw [swap L a c] at left right
  have f := force law hc gt (by omega) right (by
    rw [show x+c+(a-c)=x+a by omega]
    exact left)
  rw [Nat.add_sub_cancel,show x+c+(a-c)-c=x+((c-a)+(a-c)) by omega,
    show x+c+a=x+a+c by omega,swap L c a,swap L c a,swap L c a] at f
  exact f

/-- For odd anchors, every even x above the even-hit cutoff forces
    at least one successful odd shift. -/
theorem odd_shift (law : IsPSet L) (oa : a%2=1) (oc : c%2=1) {E : ℕ}
    (prev : NoEvenAbove L a c E) (hx : E<x) (even : x%2=0) :
    triple L a c (x+a) ∨ triple L a c (x+c) := by
  by_cases f : triple L a c (x+a)
  · exact .inl f
  right
  by_contra g
  rcases symmetric law (by omega) (by omega) (by omega) f g with h|h|h
  · exact prev _ hx even h
  · exact prev _ (by omega) (by omega) h
  exact prev _ (by omega) (by omega) h

/-- For any two odd anchors the even cutoff is exactly equivalent to
    simultaneous coverage by the two odd shifts, including equal anchors. -/
theorem shift_iff (law : IsPSet L) (oa : a%2=1) (oc : c%2=1) (E : ℕ) :
    NoEvenAbove L a c E ↔ ∀ x > E, x%2=0 →
      triple L a c (x+a) ∨ triple L a c (x+c) := by
  constructor
  · exact fun prev _ hx even => odd_shift law oa oc prev hx even
  intro cover n hn en v
  rcases lt_trichotomy a c with lt | eq | gt
  · have m := creates law (by omega) lt (by omega) v
    rw [show n+a+(c-a)=n+c by omega] at m
    exact (cover n hn en).elim m.1 m.2
  · subst c
    have no : ¬ triple L a a (n+a) :=
      fun h => ((equal_options law (by omega : 0<a) (by omega : 0<n)).mp h).1 v
    exact (cover n hn en).elim no no
  have m := creates law (by omega) gt (by omega) ((swap L a c n).mp v)
  rw [show n+c+(a-c)=n+a by omega,swap L c a,swap L c a] at m
  exact (cover n hn en).elim m.2 m.1

#print axioms shift_iff
#print axioms symmetric
#print axioms odd_shift
end BCert.PairedMiss
