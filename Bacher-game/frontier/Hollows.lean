import SecondGame
import Retention

/-!
In the initial part of a row we can follow isolated zeros exactly in
place through all earlier quotient pairs. Every exception has a
witness in one of three small lists of odd-odd outcomes.
-/
namespace BCert.Row12.Warm
open Travel Progression Early Ends
variable {L : Set Pos} {k n r : ℕ}

/-- The intervening odd quotient between samples n and n+1. -/
def mid (k n r : ℕ) := 2*k*(2*n+1)+2*r

def Mark (L : Set Pos) (k n r : ℕ) : Prop :=
  Diamond L (2*k) (mid k n r) ∨ D L (2*k-3) (mid k n r)

theorem mid_open (hr : 1 ≤ r) (fit : r+n+1≤k) : OpenPair (2*k) (mid k n r) := by
  constructor
  · rw [mid,show 2*k*(2*n+1)+2*r-2=2*k*(2*n+1)+(2*r-2) by omega,
      Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
    omega
  rw [mid,show 2*k*(2*n+1)+2*r-1=(2*k-1)*(2*n+1)+(2*r+2*n) by
    rw [Nat.sub_mul,Nat.one_mul]
    have h := Nat.mul_le_mul_right (2*n+1) (show 1 ≤ 2*k by omega)
    omega,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
  omega

theorem mid_bound (hn : 1≤n) (hk : 3≤k) : 2*(2*k)+3 < mid k n r := by
  have h := Nat.mul_le_mul_left (2*k) (show 3≤2*n+1 by omega)
  unfold mid
  omega

theorem quiet (law : IsPSet L) (hn : 1≤n) (hr : 1≤r) (fit : r+n+1≤k)
    (free : ¬Mark L k n r) :
    ¬Block L (2*k) (mid k n r) ∧ ¬H L (2*k-1) (mid k n r) := by
  have b := mid_bound (r:=r) hn (by omega : 3≤k)
  constructor
  · exact fun h => free (.inl (locate law (by omega) b (mid_open hr fit) h))
  intro h
  have q := backMixed law (by omega) (by omega) h
  rw [show 2*k-1-2=2*k-3 by omega,show 2*k-1-1=2*k-2 by omega] at q
  exact free (q.elim Or.inr (fun h' => Or.inl (Or.inl h')))

theorem slot_mid (k n r : ℕ) : slot k (n+1) r = mid k n r + 2*k := by
  unfold slot mid
  ring

theorem slot_old (k n r : ℕ) : slot k (n+1) r = slot k n r + 2*(2*k) := by
  unfold slot
  ring

theorem carryOne (law : IsPSet L) (hn : 1≤n) (hr : 1≤r) (fit : r+n+1≤k)
    (free : ¬Mark L k n r) (h : Travel.sample L k (n+1) r) : Travel.sample L k n r := by
  have z := (quiet law hn hr fit free).1
  simp only [Block,not_or] at z
  have b := mid_bound (r:=r) hn (by omega : 3≤k)
  have u := slot_mid k n r
  have v := slot_old k n r
  have s : slot k (n+1) r-2*k=mid k n r := by omega
  have q := Second.restore (secondLaws law) (by omega : 3≤2*k)
    (by omega : 3*(2*k)<slot k (n+1) r)
    (by rw [s]; exact z.1) (by rw [s];exact z.2.1) (by rw [s];exact z.2.2) h
  rw [show slot k (n+1) r-2*(2*k)=slot k n r by omega] at q
  exact q

def Hollow (w : ℕ → Prop) (r : ℕ) := w (r-1) ∧ ¬w r ∧ w (r+1)

def Alert (L : Set Pos) (k n r : ℕ) :=
  Mark L k n (r-1) ∨ Mark L k n r ∨ Mark L k n (r+1)

theorem hold (law : IsPSet L) (hn : 1≤n) (hr : 2≤r) (fit : r+n+2≤k)
    (free : ¬Alert L k n r) (h : Hollow (Travel.sample L k (n+1)) r) :
    Hollow (Travel.sample L k n) r := by
  simp only [Alert,not_or] at free
  have a := carryOne law hn (by omega) (by omega) free.1 h.1
  have c := carryOne law hn (by omega) (by omega) free.2.2 h.2.2
  refine ⟨a,?_,c⟩
  have m := quiet law hn (by omega) (by omega) free.2.1
  have bounds := mid_bound (r:=r) hn (by omega : 3≤k)
  have u := slot_mid k n r
  have v := slot_old k n r
  have d : 4*(2*k)+2 ≤ slot k (n+1) r := by
    have w := Nat.mul_le_mul_left (2*k) (show 4 ≤ 2*(n+1) by omega)
    unfold slot
    omega
  have q : ((slot k (n+1) r-1)/(2*k))%2=0 := by
    rw [slot,show 2*k*(2*(n+1))+2*r-1=2*k*(2*(n+1))+(2*r-1) by omega,
      Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
    omega
  have q' : ((slot k (n+1) r-2)/(2*k-1))%2=0 := by
    rw [slot,show 2*k*(2*(n+1))+2*r-2=(2*k-1)*(2*(n+1))+(2*n+2*r) by
      rw [Nat.sub_mul,Nat.one_mul]
      have g := Nat.mul_le_mul_right (2*(n+1)) (show 1 ≤ 2*k by omega)
      omega,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
    omega
  have s : slot k (n+1) r-2*k=mid k n r := by omega
  have z := Second.retainZero (secondLaws law) (by omega) d q q'
    (by rw [s];exact fun e => m.1 (.inl e)) (by rw [s];exact m.2)
    (by rw [show slot k (n+1) r-2=slot k (n+1) (r-1) by unfold slot;omega];exact h.1)
    h.2.1 (by rw [show slot k (n+1) r-2*(2*k)+2=slot k n (r+1) by unfold slot;ring_nf;omega];exact c)
  rw [show slot k (n+1) r-2*(2*k)=slot k n r by omega] at z
  exact z

/-- A local claim across the entire history. -/
def Paid (L : Set Pos) (k r : ℕ) :=
  ∃ n, 1 ≤ n ∧ n < horizon k ∧ Alert L k n r

theorem descend (law : IsPSet L) (hk : 5≤k) (hr : 2≤r) (fit : r+horizon k<k)
    (endBit : Hollow (Probe L 1 k) r) :
    Hollow (Travel.sample L k 1) r ∨ Paid L k r := by
  by_cases yes : Paid L k r
  · exact Or.inr yes
  left
  have ind (n : ℕ) (pos : 1≤n) (up : n≤horizon k) (h : Hollow (Travel.sample L k n) r) :
      Hollow (Travel.sample L k 1) r := by
    induction n, pos using Nat.le_induction with
    | base => exact h
    | succ n hn ih =>
      exact ih (by omega) (hold law hn hr (by omega)
        (fun v => yes ⟨n,hn,up,v⟩) h)
  apply ind (horizon k) (by unfold horizon;omega) le_rfl
  unfold Hollow
  rw [quick law hk (by omega),quick law hk (by omega),quick law hk (by omega)]
  exact endBit

/-- In the aligned class, perfect alternation forces at least one
    off-phase odd-odd outcome in a specified narrow band. -/
theorem necessary (law : IsPSet L) (big : 139≤k) (md : 70 ∣ k+1)
    (h : Twin L k 8) : Paid L k 5 ∨ Paid L k 7 := by
  have a : Hollow (Probe L 1 k) 5 :=
    ⟨(h.1 4 (by decide) (by decide)).mpr (by decide),
      fun g => (by decide : ¬(5:ℕ)%2=0) ((h.1 5 (by decide) (by decide)).mp g),
      (h.1 6 (by decide) (by decide)).mpr (by decide)⟩
  have b : Hollow (Probe L 1 k) 7 :=
    ⟨(h.1 6 (by decide) (by decide)).mpr (by decide),
      fun g => (by decide : ¬(7:ℕ)%2=0) ((h.1 7 (by decide) (by decide)).mp g),
      (h.1 8 (by decide) (by decide)).mpr (by decide)⟩
  rcases descend law (by omega) (by decide) (by unfold horizon;omega) a with h₁|h₁
  · rcases descend law (by omega) (by decide) (by unfold horizon;omega) b with h₂|h₂
    · exact False.elim ((noEarly law big md) ⟨h₁.1,h₁.2.1,h₂.1,h₂.2.1⟩)
    exact Or.inr h₂
  exact Or.inl h₁

theorem progression (law : IsPSet L) (none : ¬Family) :
    ∃ s : Ends.Course, ∀ k, s.has k →
      139≤k ∧ 70 ∣ k+1 ∧ (Paid L k 5 ∨ Paid L k 7) := by
  obtain ⟨s,ok⟩ := twins law none 8 139
  refine ⟨s,fun k h => ?_⟩
  obtain ⟨b,a,t⟩ := ok k h
  have p := a 5 (by decide) (by decide)
  have q := a 7 (by decide) (by decide)
  have d : 70 ∣ k+1 := by omega
  exact ⟨by omega,d,necessary law (by omega) d t⟩

#print axioms necessary
#print axioms progression
#print axioms quiet
#print axioms carryOne
#print axioms hold
#print axioms descend
end BCert.Row12.Warm
