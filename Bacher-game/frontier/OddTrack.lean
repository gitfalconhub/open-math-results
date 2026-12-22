import OddGoodNext

/- A progression of losing positions in the lower row determines the
   complete pattern on multiples of the sum in the next row. -/
namespace BCert.OddRow
open Multiset
open EvenRay (triple options)
open PairWindow (pair)
variable {L : Set Pos} {a b : ℕ}

theorem tied (law : IsPSet L) (pa : 0<a) (lt : a<b) :
    triple L a b b ↔ pair b a ∉ L ∧ ¬triple L a (b-a) b := by
  have pp : ∀ u ∈ [b,b,a], 0<u := by simp; omega
  have E : children [b,b,a] = [[b,a],[b-a,b,a],[b-a,b,a]] := by
    simp [children,picks,play,max_eq_left lt.le,min_eq_right lt.le,lt.ne']
  have H := law (↑[b,b,a])
  simp only [move_iff _ pp,E,List.mem_cons,List.not_mem_nil,or_false,or_self] at H
  change (↑[b,b,a] : Pos) ∈ L ↔ _
  rw [H]
  have swap : (↑[b-a,b,a] : Pos) = b ::ₘ (b-a) ::ₘ a ::ₘ 0 := cons_swap (b-a) b (a ::ₘ (0 : Pos))
  constructor
  · intro h
    exact ⟨h _ ⟨_,.inl rfl,rfl⟩,h _ ⟨_,.inr rfl,swap⟩⟩
  · rintro ⟨u,v⟩ _ ⟨_,e,rfl⟩
    rcases e with rfl|rfl
    · exact u
    rw [swap]
    exact v

/-- Only this one progression of misses is needed. -/
theorem track (law : IsPSet L) (pa : 0<a) (lt : a<b) (fail : pair b a ∉ L)
    (clear : ∀ j : ℕ, ¬triple L a (b-a) (b+(a+b)*j)) (j : ℕ) :
    triple L a b (b+(a+b)*j) := by
  induction j with
  | zero =>
    simpa using (tied law pa lt).mpr ⟨fail,by simpa using clear 0⟩
  | succ j ih =>
    have e := clear (j+1)
    rw [Nat.mul_succ,←Nat.add_assoc] at e ⊢
    exact sum_move law pa lt (by omega) ih e

theorem toggle_sum (law : IsPSet L) (pa : 0<a) (lt : a<b)
    (line : ∀ j : ℕ, triple L a b (b+(a+b)*j)) (m : ℕ) (pos : 0 < m) :
    triple L a (a+b) ((a+b)*(m+1)) ↔ ¬triple L a (a+b) ((a+b)*m) := by
  have x := line m
  have hb : 0<(a+b)*m := Nat.mul_pos (by omega) pos
  rw [Nat.mul_succ,options law pa (by omega : a<a+b) (by omega),
    show a+b-a=b by omega, show (a+b)*m+(a+b)-a=b+(a+b)*m by omega,
    Nat.add_sub_cancel]
  have no : ¬triple L a b ((a+b)*m+(a+b)) := by
    rw [show (a+b)*m+(a+b)=b+(a+b)*m+a by omega]
    exact excludeA law pa (by omega) x
  have no' : ¬triple L a (a+b) (b+(a+b)*m) := by
    intro u
    have e := ((options law pa (by omega : a<a+b)
      (by have := Nat.le_mul_of_pos_right (a+b) pos; omega : a+b < b+(a+b)*m)).mp u).1
    rw [show a+b-a=b by omega] at e
    exact e x
  rw [and_iff_right no,and_iff_right no']

theorem multiples_sum (law : IsPSet L) (pa : 0<a) (lt : a<b) (fail : pair b a ∉ L)
    (clear : ∀ j : ℕ, ¬triple L a (b-a) (b+(a+b)*j)) (m : ℕ) (pos : 0 < m) :
    triple L a (a+b) ((a+b)*m) ↔ m%2=0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : m=0
    · subst m
      rw [Nat.mul_one,tied law pa (by omega)]
      have ok : pair (a+b) a ∈ L := by
        rw [Nat.add_comm, PairWindow.subtract law b a (by omega) pa]
        exact fail
      exact iff_of_false (fun h => h.1 ok) (by decide)
    rw [toggle_sum law pa lt (track law pa lt fail clear) m (by omega),ih (by omega)]
    omega

#print axioms tied
#print axioms track
#print axioms toggle_sum
#print axioms multiples_sum
end BCert.OddRow
