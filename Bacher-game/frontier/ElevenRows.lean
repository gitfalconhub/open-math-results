import ElevenSeeds

 /- Reduce the game to the two residues needed for the period lower bound
    at scale 11. The six fixed rows are the same as in OffRows. -/
namespace BCert.Eleven
open EvenRay (triple)
open Multiset
open PairWindow (pair)
variable {L : Set Pos} {b q r : ℕ}

def Chosen (r : ℕ) := r=2 ∨ r=7

def Row (b : ℕ) : Prop := b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=7 ∨ b=10
def Side (b : ℕ) : Prop := b=1 ∨ b=3 ∨ b=10

def V (L : Set Pos) (r b q : ℕ) := triple L (11*A b) (11*b) (11*q+r)

private def Child (L : Set Pos) (r b q : ℕ) :=
  if b=1 then pair (11*q+r) 11 ∈ L else V L r (prev b) q

private def C (r b q : ℕ) := if b=1 then P r 1 q else T r (prev b) q

private theorem two (law : IsPSet L) (pr : 0 < r) (h : 1≤q) :
    V L r 1 q ↔ ¬Child L r 1 q ∧ ¬V L r 1 (q-1) ∧ ¬V L r 1 (q-1) := by
  have pp : ∀ u ∈ [11*q+r,11,11], 0<u := by simp;omega
  have hi : 11<11*q+r := by omega
  have E : children [11*q+r,11,11] =
      [[11*(q-1)+r,11,11],[11*(q-1)+r,11,11],[11*q+r,11]] := by
    simp [children,picks,play,max_eq_left hi.le,min_eq_right hi.le,
      hi.ne',show 11*q+r-11=11*(q-1)+r by omega]
  have H := law (↑[11*q+r,11,11])
  simp only [move_iff _ pp,E,List.mem_cons,List.not_mem_nil,or_false] at H
  change (↑[11*q+r,11,11] : Pos) ∈ L ↔ _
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

private theorem options (law : IsPSet L) (pr : 0 < r) (hb : Row b) (hq : b≤q) :
    V L r b q ↔ ¬Child L r b q ∧ ¬V L r b (q-A b) ∧ ¬V L r b (q-b) := by
  have eq (a b : ℕ) (pa : 0<a) (h : a<b) (g : b≤q) :
      triple L (11*a) (11*b) (11*q+r) ↔ ¬triple L (11*a) (11*b-11*a) (11*q+r) ∧
        ¬triple L (11*a) (11*b) (11*(q-a)+r) ∧ ¬triple L (11*a) (11*b) (11*(q-b)+r) := by
    rw [EvenRay.options law (by omega : 0<11*a) (by omega : 11*a<11*b)
      (by omega : 11*b<11*q+r),
      show 11*q+r-11*a=11*(q-a)+r by omega,show 11*q+r-11*b=11*(q-b)+r by omega]
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  · exact two law pr hq
  · exact eq 1 2 (by decide) (by decide) hq
  · exact eq 1 3 (by decide) (by decide) hq
  · have e := eq 3 4 (by decide) (by decide) hq
    have comm : triple L (11*3) (11*4-11*3) (11*q+r) ↔ V L r 3 q := by
      change (11*q+r) ::ₘ 11 ::ₘ 33 ::ₘ 0 ∈ L ↔ (11*q+r) ::ₘ 33 ::ₘ 11 ::ₘ 0 ∈ L
      rw [cons_swap 11 33]
    rw [comm] at e
    exact e
  · exact eq 3 7 (by decide) (by decide) hq
  · exact eq 3 10 (by decide) (by decide) hq

theorem periodicT (r b : ℕ) (high : 60≤q) : T r b (q+per r) = T r b q := by
  unfold T
  rw [if_neg (by omega : ¬q+per r<60),if_neg (by omega : ¬q<60),Nat.add_mod_right]

theorem periodicP (r b q : ℕ) : P r b (q+per r) = P r b q := by
  unfold P per
  split <;> congr 1 <;> omega

private def trial (r b q : ℕ) : Bool :=
  T r b q == (!C r b q && !T r b (q-A b) && !T r b (q-b))

private def duel (r b q : ℕ) : Bool := P r b q == !P r b (q-b)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem t_step (hr : Chosen r) (hb : Row b) (hq : b≤q) :
    T r b q = (!C r b q && !T r b (q-A b) && !T r b (q-b)) := by
  unfold Row at hb
  suffices trial r b q = true by simpa only [trial,beq_iff_eq] using this
  apply OddGood.Small.cover (b:=b-1) (f:=trial r b) (s:=70) (p:=per r)
    (by unfold per;split <;> omega) (by omega) _ _ (by omega : b-1<q)
  · rcases hr with rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  intro j hj
  have ha : A b ≤ 3 := by unfold A;split <;> omega
  unfold trial C
  rw [periodicT r b (by omega),periodicP,periodicT r (prev b) (by omega),
    show j+per r-A b=j-A b+per r by omega,periodicT r b (by omega),
    show j+per r-b=j-b+per r by omega,periodicT r b (by omega)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem p_step (hr : Chosen r) (hb : Side b) (hq : b≤q) :
    P r b q = !P r b (q-b) := by
  unfold Side at hb
  suffices duel r b q = true by simpa only [duel,beq_iff_eq] using this
  apply OddGood.Small.cover (b:=b-1) (f:=duel r b) (s:=10) (p:=per r)
    (by unfold per;split <;> omega) (by omega) _ _ (by omega : b-1<q)
  · rcases hr with rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> decide +kernel
  intro j hj
  unfold duel
  rw [periodicP r b j,show j+per r-b=j-b+per r by omega,periodicP]

theorem pair_out (law : IsPSet L) (hr : Chosen r) (hb : Side b) (q : ℕ) :
    pair (11*q+r) (11*b) ∈ L ↔ P r b q = true := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases e : q<b
    · rcases hr with rfl|rfl
      · exact pairs2 law hb e
      exact pairs7 law hb e
    have pr : 0<r := by unfold Chosen at hr; omega
    have pb : 0<b := by unfold Side at hb;omega
    have sub := PairWindow.subtract law (11*(q-b)+r) (11*b) (by omega) (by omega)
    rw [show 11*(q-b)+r+11*b=11*q+r by omega] at sub
    rw [sub,p_step hr hb (by omega)]
    exact (not_congr (ih (q-b) (by omega))).trans (by simp)

theorem triple_out (law : IsPSet L) (hr : Chosen r) (hb : Row b) (q : ℕ) : V L r b q ↔ T r b q = true := by
  induction b using Nat.strong_induction_on generalizing q with
  | h b ih =>
    have bounds : 0<A b ∧ A b ≤ b := by unfold Row at hb;unfold A;split <;> omega
    induction q using Nat.strong_induction_on with
    | h q prevq =>
      by_cases e : q<b
      · rcases hr with rfl|rfl
        · exact triples2 law hb e
        exact triples7 law hb e
      have pr : 0<r := by unfold Chosen at hr; omega
      have child : Child L r b q ↔ C r b q = true := by
        unfold Child C
        split
        · exact pair_out law hr (b:=1) (.inl rfl) q
        exact ih (prev b) (by unfold prev;split <;>omega)
          (by unfold Row at *; unfold prev;split <;>omega) q
      have earlier : V L r b (q-A b) ↔ T r b (q-A b) = true := prevq (q-A b) (by omega)
      have later : V L r b (q-b) ↔ T r b (q-b) = true := prevq (q-b) (by omega)
      rw [options law pr hb (by omega),t_step hr hb (by omega)]
      simp only [child,earlier,later]
      simp [and_assoc]

#print axioms triple_out
#print axioms pair_out
end BCert.Eleven
