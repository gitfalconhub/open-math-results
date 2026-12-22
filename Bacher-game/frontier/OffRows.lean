import OffSeeds

/- A certificate on every odd fresh heap n=2q+1. The previous row comes
   from choosing the two fixed heaps. Equal twos leave a pair. -/
namespace BCert.OffGrid
open EvenRay (triple)
open Multiset
open PairWindow (pair)
variable {L : Set Pos} {b q : ℕ}

def Row (b : ℕ) : Prop := b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=7 ∨ b=10
def Side (b : ℕ) : Prop := b=1 ∨ b=3 ∨ b=10

def V (L : Set Pos) (b q : ℕ) := triple L (2*A b) (2*b) (2*q+1)

private def Child (L : Set Pos) (b q : ℕ) :=
  if b=1 then pair (2*q+1) 2 ∈ L else V L (prev b) q

private def C (b q : ℕ) := if b=1 then P 1 q else T (prev b) q

private theorem two (law : IsPSet L) (h : 1≤q) :
    V L 1 q ↔ ¬Child L 1 q ∧ ¬V L 1 (q-1) ∧ ¬V L 1 (q-1) := by
  have pp : ∀ u ∈ [2*q+1,2,2], 0<u := by simp
  have hi : 2<2*q+1 := by omega
  have E : children [2*q+1,2,2] =
      [[2*(q-1)+1,2,2],[2*(q-1)+1,2,2],[2*q+1,2]] := by
    simp [children,picks,play,max_eq_left hi.le,min_eq_right hi.le,
      hi.ne',show 2*q+1-2=2*(q-1)+1 by omega]
  have H := law (↑[2*q+1,2,2])
  simp only [move_iff _ pp,E,List.mem_cons,List.not_mem_nil,or_false] at H
  change (↑[2*q+1,2,2] : Pos) ∈ L ↔ _
  rw [H]
  constructor
  · intro u
    exact ⟨fun v => u _ ⟨_,.inr (.inr rfl),rfl⟩ v,
      fun v => u _ ⟨_,.inr (.inl rfl),rfl⟩ v,fun v => u _ ⟨_,.inl rfl,rfl⟩ v⟩
  · rintro ⟨x,y,z⟩ _ ⟨t,ht,rfl⟩
    rcases ht with rfl|rfl|rfl
    · exact z
    · exact y
    exact x

private theorem options (law : IsPSet L) (hb : Row b) (hq : b≤q) :
    V L b q ↔ ¬Child L b q ∧ ¬V L b (q-A b) ∧ ¬V L b (q-b) := by
  have eq (a b : ℕ) (pa : 0<a) (h : a<b) (g : b≤q) :
      triple L (2*a) (2*b) (2*q+1) ↔ ¬triple L (2*a) (2*b-2*a) (2*q+1) ∧
        ¬triple L (2*a) (2*b) (2*(q-a)+1) ∧ ¬triple L (2*a) (2*b) (2*(q-b)+1) := by
    rw [EvenRay.options law (by omega : 0<2*a) (by omega : 2*a<2*b)
      (by omega : 2*b<2*q+1),
      show 2*q+1-2*a=2*(q-a)+1 by omega,show 2*q+1-2*b=2*(q-b)+1 by omega]
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  · exact two law hq
  · exact eq 1 2 (by decide) (by decide) hq
  · exact eq 1 3 (by decide) (by decide) hq
  · have e := eq 3 4 (by decide) (by decide) hq
    have comm : triple L (2*3) (2*4-2*3) (2*q+1) ↔ V L 3 q := by
      change (2*q+1) ::ₘ 2 ::ₘ 6 ::ₘ 0 ∈ L ↔ (2*q+1) ::ₘ 6 ::ₘ 2 ::ₘ 0 ∈ L
      rw [cons_swap 2 6]
    rw [comm] at e
    exact e
  · exact eq 3 7 (by decide) (by decide) hq
  · exact eq 3 10 (by decide) (by decide) hq

theorem periodicT (b : ℕ) (high : 40≤q) : T b (q+120) = T b q := by
  unfold T
  rw [if_neg (by omega : ¬q+120<40),if_neg (by omega : ¬q<40),
    show (q+120)%40=q%40 by omega]

theorem periodicP (b q : ℕ) : P b (q+120) = P b q := by
  unfold P
  rw [Nat.add_mod_right]

private def trial (b q : ℕ) : Bool :=
  T b q == (!C b q && !T b (q-A b) && !T b (q-b))

private def duel (b q : ℕ) : Bool := P b q == !P b (q-b)

set_option maxRecDepth 4096 in
private theorem t_step (hb : Row b) (hq : b≤q) :
    T b q = (!C b q && !T b (q-A b) && !T b (q-b)) := by
  unfold Row at hb
  suffices trial b q = true by simpa only [trial,beq_iff_eq] using this
  apply OddGood.Small.cover (b:=b-1) (f:=trial b) (s:=50) (p:=120)
    (by decide) (by omega) _ _ (by omega : b-1<q)
  · rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  intro j hj
  have ha : A b ≤ 3 := by unfold A;split <;> omega
  unfold trial C
  rw [periodicT b (by omega), periodicP, periodicT (prev b) (by omega),
    show j+120-A b=j-A b+120 by omega,periodicT b (by omega),
    show j+120-b=j-b+120 by omega,periodicT b (by omega)]

set_option maxRecDepth 4096 in
private theorem p_step (hb : Side b) (hq : b≤q) :
    P b q = !P b (q-b) := by
  unfold Side at hb
  suffices duel b q = true by simpa only [duel,beq_iff_eq] using this
  apply OddGood.Small.cover (b:=b-1) (f:=duel b) (s:=10) (p:=120)
    (by decide) (by omega) _ _ (by omega : b-1<q)
  · rcases hb with rfl|rfl|rfl <;> decide +kernel
  intro j hj
  unfold duel
  rw [periodicP b j, show j+120-b=j-b+120 by omega, periodicP]

theorem pair_out (law : IsPSet L) (hb : Side b) (q : ℕ) :
    pair (2*q+1) (2*b) ∈ L ↔ P b q = true := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases e : q<b
    · exact pairs law hb e
    have pb : 0<b := by unfold Side at hb;omega
    have sub := PairWindow.subtract law (2*(q-b)+1) (2*b) (by omega) (by omega)
    rw [show 2*(q-b)+1+2*b=2*q+1 by omega] at sub
    rw [sub,p_step hb (by omega)]
    exact (not_congr (ih (q-b) (by omega))).trans (by simp)

theorem triple_out (law : IsPSet L) (hb : Row b) (q : ℕ) : V L b q ↔ T b q = true := by
  induction b using Nat.strong_induction_on generalizing q with
  | h b ih =>
    have bounds : 0<A b ∧ A b ≤ b := by unfold Row at hb;unfold A;split <;> omega
    induction q using Nat.strong_induction_on with
    | h q prevq =>
      by_cases e : q<b
      · exact triples law hb e
      have child : Child L b q ↔ C b q = true := by
        unfold Child C
        split
        · exact pair_out law (b:=1) (.inl rfl) q
        exact ih (prev b) (by unfold prev;split <;>omega)
          (by unfold Row at *; unfold prev;split <;>omega) q
      have earlier : V L b (q-A b) ↔ T b (q-A b) = true := prevq (q-A b) (by omega)
      have later : V L b (q-b) ↔ T b (q-b) = true := prevq (q-b) (by omega)
      rw [options law hb (by omega),t_step hb (by omega)]
      simp only [child,earlier,later]
      simp [and_assoc]

#print axioms triple_out
#print axioms pair_out
end BCert.OffGrid
