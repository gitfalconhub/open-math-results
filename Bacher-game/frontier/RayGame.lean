import RayVisit
import PairWindow
import BacherTriple

/- Connection of the recurrence to the multiset game. The explicit three-move
   enumeration is adapted from BCert.FourTail.options in FourSeed.lean.
   The anchored triple rule is UlteriorAI's reduction R1 on MO 401753. -/
namespace BCert.EvenRay
open Multiset

variable {L : Set Pos} {a b n T : ℕ}

def triple (L : Set Pos) (a b n : ℕ) : Prop := n ::ₘ b ::ₘ a ::ₘ 0 ∈ L

private theorem comm (L : Set Pos) (a b n : ℕ) : triple L a b n ↔ triple L b a n := by
  unfold triple
  rw [cons_swap b a]

theorem options (law : IsPSet L) (ha : 0<a) (hb : a < b) (hn : b < n) :
    triple L a b n ↔ ¬ triple L a (b-a) n ∧ ¬ triple L a b (n-a) ∧
      ¬ triple L a b (n-b) := by
  have pp : ∀ u ∈ [n,b,a], 0<u := by simp;omega
  have nb : n≠b := by omega
  have na : n≠a := by omega
  have ba : b≠a := by omega
  have E : children [n,b,a] = [[n-b,b,a],[n-a,b,a],[b-a,n,a]] := by
    simp [children,picks,play,max_eq_left hn.le, min_eq_right hn.le, max_eq_left hb.le,
      min_eq_right hb.le,max_eq_left (show a≤n by omega),min_eq_right (show a≤n by omega),
      nb,na,ba]
  have H := law (↑[n,b,a])
  simp only [move_iff _ pp,E,List.mem_cons,List.not_mem_nil,or_false] at H
  change (↑[n,b,a] : Pos) ∈ L ↔ _
  rw [H]
  have swap : (↑[b-a,n,a] : Pos) = n ::ₘ (b-a) ::ₘ a ::ₘ 0 :=
    cons_swap (b-a) n (a ::ₘ (0 : Pos))
  constructor
  · intro q
    exact ⟨fun h => q _ ⟨_,.inr (.inr rfl),swap⟩ h,
      q _ ⟨_,.inr (.inl rfl),rfl⟩,q _ ⟨_,.inl rfl,rfl⟩⟩
  · rintro ⟨p,q,r⟩ _ ⟨t,dt,rfl⟩
    rcases dt with rfl|rfl|rfl
    · exact r
    · exact q
    · rw [swap]; exact p

private theorem rows (law : IsPSet L) (ha : 0<a) (lt : a<b) (hb : b<T) :
    Law a b T (triple L a b) (triple L a (b-a)) := by
  intro t ht
  rw [options law ha lt (show b<t by omega)]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

private theorem ban (law : IsPSet L) (ha : 0<a) (hn : 0<n) (v : triple L a b n) :
    ¬triple L a b (n+a) := by
  intro yes
  have m : Move ((n+a) ::ₘ b ::ₘ a ::ₘ 0) (n ::ₘ b ::ₘ a ::ₘ 0) :=
    ⟨n+a,a,cons_le_cons _ (singleton_le.mpr (by simp)),ha,by omega,
      by rw [if_neg (show n+a≠a by omega),erase_cons_head,Nat.add_sub_cancel]⟩
  exact (law _).mp yes _ m v

private theorem some_ordered (law : IsPSet L) (ha : 0<a) (lt : a<b) (T : ℕ) :
    ∃ n≥T, triple L a b n := by
  classical
  by_contra empty
  have all (t : ℕ) (ht : T+b<t) : triple L a (b-a) t := by
    by_contra no
    exact empty ⟨t,by omega,(options law ha lt (by omega : b<t)).mpr
      ⟨no,fun v => empty ⟨t-a,by omega,v⟩,fun v => empty ⟨t-b,by omega,v⟩⟩⟩
  exact ban law ha (show 0<T+b+1 by omega) (all _ (by omega)) (all _ (by omega))

/-- The induction step works for every coprime odd b above the even anchor.
    Only the normalized clock of the preceding row has to be supplied. -/
theorem next_row (law : IsPSet L) (ha : 2≤a) (even : a%2=0)
    (lt : a<b) (cop : a.Coprime b) (odd : b%2=1) (hb : b<T)
    (prev : Clock a T (triple L a (b-a))) :
    Clock a (T+2*a*(a+b)) (triple L a b) := by
  refine climb (rows law (by omega) lt hb) prev (by omega) (by omega) cop odd hb.le ?_ ?_
  · rcases lt_or_gt_of_ne (show a ≠ b-a by omega) with less|more
    · exact some_ordered law (by omega) less T
    obtain ⟨t,ht,yes⟩ := some_ordered law (by omega) more T
    exact ⟨t,ht,(comm _ _ _ _).mp yes⟩
  · exact fun n hn v => ban law (by omega) (by omega) v

private theorem with_one (law : IsPSet L) (ha : 0<a) (hn : 0<n) :
    triple L a 1 n ↔
      (a%2=1 ∧ n%2=1) ∨ (a%2=0 ∧ n%2=0 ∧ PairWindow.pair n a ∈ L) := by
  unfold triple
  rw [cons_swap n 1,cons_swap n a,PairWindow.swap n a]
  exact BacherTriple.triple_outcome law ha hn

theorem one (law : IsPSet L) (ha : 2≤a) (even : a%2=0) :
    Clock a 1 (triple L a 1) := by
  intro t ht
  have pa : 0<a := by omega
  rw [with_one law pa (by omega : 0<t+2*a), with_one law pa ht,
      show t+2*a=t+a+a by omega, PairWindow.subtract law (t+a) a (by omega) pa,
      PairWindow.subtract law t a ht pa]
  simp only [Nat.add_mod,even,Nat.add_zero,Nat.mod_mod,not_not]

theorem below (law : IsPSet L) (ha : 2≤a) (even : a%2=0) (eq : b+1=a) :
    Clock a (a+1+b) (triple L a b) := by
  have pb : 0<b := by omega
  have h (t : ℕ) (ht : a<t) :
      triple L b a t ↔ ¬(t%2=1) ∧ ¬triple L b a (t-b) ∧ ¬triple L b a (t-a) := by
    rw [options law pb (by omega) ht,show a-b=1 by omega,with_one law pb (by omega : 0<t)]
    simp [show b%2=1 by omega]
  have no (t : ℕ) (ht : a<t) (odd : t%2=1) : ¬triple L b a t :=
    fun v => ((h t ht).mp v).1 odd
  have alt (t : ℕ) (ht : a+1+b≤t) (et : t%2=0) :
      triple L b a t ↔ ¬triple L b a (t-a) := by
    rw [h t (by omega),and_iff_right (by omega : ¬t%2=1),and_iff_right (no _ (by omega) (by omega))]
  intro t ht
  rw [comm L a b,comm L a b]
  by_cases e : t%2=0
  · rw [alt (t+2*a) (by omega) (by omega),show t+2*a-a=t+a by omega,
       alt (t+a) (by omega) (by omega),Nat.add_sub_cancel,not_not]
  exact iff_of_false (no _ (by omega) (by omega)) (no _ (by omega) (by omega))

#print axioms next_row
#print axioms one
#print axioms below
end BCert.EvenRay
