import AllSeeds
import PairWindow

/- Rigidity of triples with a pile of size two. The tail-law observation
   came from the Obstructions Analyst, Gemini Helium High via Antigravity.
   We give an explicit threshold and a direct proof from the game recurrence. -/

namespace BCert.Two
open Multiset
variable {L : Set Pos} {b n : ℕ}

def F (L : Set Pos) (b n : ℕ) : Prop := n ::ₘ b ::ₘ 2 ::ₘ 0 ∈ L

theorem options (law : IsPSet L) (hb : 2 < b) (hn : b < n) :
    F L b n ↔ ¬ F L (b-2) n ∧ ¬ F L b (n-2) ∧ ¬ F L b (n-b) := by
  have pp : ∀ a ∈ [n,b,2], 0<a := by simp;omega
  have nb : n≠b := by omega
  have n2 : n≠2 := by omega
  have b2 : b≠2 := by omega
  have E : children [n,b,2] = [[n-b,b,2],[n-2,b,2],[b-2,n,2]] := by
    simp [children,picks,play,max_eq_left hn.le, min_eq_right hn.le, max_eq_left hb.le,
      min_eq_right hb.le,max_eq_left (show 2≤n by omega),min_eq_right (show 2≤n by omega),
      nb,n2,b2]
  have H := law (↑[n,b,2])
  simp only [move_iff _ pp,E,List.mem_cons,List.not_mem_nil,or_false] at H
  change (↑[n,b,2] : Pos) ∈ L ↔ _
  rw [H]
  have swap : (↑[b-2,n,2] : Pos) = n ::ₘ (b-2) ::ₘ 2 ::ₘ 0 := cons_swap (b-2) n (2 ::ₘ (0 : Pos))
  constructor
  · intro q
    exact ⟨fun h => q _ ⟨_,.inr (.inr rfl),swap⟩ h,
      q _ ⟨_,.inr (.inl rfl),rfl⟩,q _ ⟨_,.inl rfl,rfl⟩⟩
  · rintro ⟨p,q,r⟩ _ ⟨t,dt,rfl⟩
    rcases dt with rfl|rfl|rfl
    · exact r
    · exact q
    · rw [swap]; exact p

def target (b : ℕ) := if b%4=1 then 0 else 3
def threshold (b : ℕ) := 2*(b+1)^2


set_option maxHeartbeats 2000000 in
theorem row_step (law : IsPSet L) (hb : 2 < b) (odd : b%2=1)
    {m : ℕ} (big : b<m) (prev : ∀ t ≥ m, F L (b-2) t ↔ t%4=target (b-2))
    (hn : m+6*b+4≤n) : F L b n ↔ n%4=target b := by
  let c := target b
  let z := target (b-2)
  let a := (c+2)%4
  let y := (c+b)%4
  have cases : (b%4=1 ∧ c=0 ∧ z=3 ∧ a=2 ∧ y=1) ∨
      (b%4=3 ∧ c=3 ∧ z=0 ∧ a=1 ∧ y=2) := by
    unfold y a c z target
    split_ifs <;> omega
  have ban (t : ℕ) (ht : m≤t) (hz : t%4=z) : ¬F L b t :=
    fun h => ((options law hb (by omega : b<t)).mp h).1 ((prev _ ht).mpr hz)
  have free (t : ℕ) (ht : m≤t) (nz : t%4≠z) :
      F L b t ↔ ¬ F L b (t-2) ∧ ¬ F L b (t-b) := by
    rw [options law hb (by omega), prev t ht]
    exact and_iff_right nz
  have main (t : ℕ) (ht : m+b≤t) (hc : t%4=c) :
      F L b t ↔ ¬ F L b (t-2) := by
    rw [free t (by omega) (by omega)]
    exact and_iff_left (ban _ (by omega) (by omega))
  have mid (t : ℕ) (ht : m+2≤t) (hy : t%4=y) :
      F L b t ↔ ¬ F L b (t-b) := by
    rw [free t (by omega) (by omega)]
    exact and_iff_right (ban _ (by omega) (by omega))
  have descend (t : ℕ) (ht : m+3*b≤t) (ha : t%4=a) (f : F L b t) :
      F L b (t-4) ∧ ¬F L b (t-(2*b+2)) := by
    rw [free t (by omega) (by omega),main (t-2) (by omega) (by omega),
        mid (t-b) (by omega) (by omega),main (t-b-b) (by omega) (by omega),
        show t-2-2=t-4 by omega, show t-b-b-2=t-(2*b+2) by omega] at f
    exact ⟨not_not.mp f.1,not_not.mp f.2⟩
  have no (t : ℕ) (ht : m+5*b+2≤t) (ha : t%4=a) : ¬F L b t := by
    intro f
    have run (j : ℕ) (hj : 4*j≤2*b+2) : F L b (t-4*j) := by
      induction j with
      | zero => simpa using f
      | succ j ih =>
        rw [show t-4*(j+1)=t-4*j-4 by omega]
        exact (descend (t-4*j) (by omega) (by omega) (ih (by omega))).1
    apply (descend t (by omega) ha f).2
    rw [show 2*b+2=4*((b+1)/2) by omega]
    exact run _ (by omega)
  have yes (t : ℕ) (ht : m+5*b+4≤t) (hc : t%4=c) : F L b t :=
    (main t (by omega) hc).mpr (no _ (by omega) (by omega))
  change F L b n ↔ n%4=c
  refine ⟨fun f => ?_,yes n (by omega)⟩
  by_contra h
  have N : n%4≠a := fun ha => no n (by omega) ha f
  have Z : n%4≠z := fun hz => ban n (by omega) hz f
  exact (mid n (by omega) (by omega)).mp f (yes _ (by omega) (by omega))

#print axioms options
#print axioms row_step
end BCert.Two
