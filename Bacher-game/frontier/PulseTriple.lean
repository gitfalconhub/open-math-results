import PulseSite
import FlowLine

namespace BCert.Row12.Neighbors
open Window Horizon Powers
variable {L : Set Pos} {k N a t : ℕ}

def isolated (v : Word) (a : ℕ) : Prop := ¬ v a ∧ v (a+1) ∧ ¬ v (a+2)

def retained (L : Set Pos) (k a : ℕ) : Prop :=
  ∀ t, k/3-1 ≤ t → isolated (Travel.sample L k t) a

theorem future (law : IsPSet L) (hk : 12≤k) (ht : k/3+1≤t) :
    Travel.sample L k t = Ends.atHeap L k := by
  induction t, ht using Nat.le_induction with
  | base => exact fast_read law (by omega)
  | succ t h ih =>
    rw [← ih]
    funext j
    have hi : Faster.onset (2*k) ≤ 2*k*(2*t)+2*j := by
      rw [Faster.onset,if_neg (by omega),if_neg (by omega),fast_time _ (by omega)]
      have v := Nat.mul_le_mul_left (2*k-1) (show fastTime k ≤ 2*t by unfold fastTime;omega)
      have u := Nat.mul_le_mul_right (2*t) (show 1≤2*k by omega)
      rw [Nat.sub_mul (2*k) 1 (2*t),Nat.one_mul] at v
      omega
    have q := (Faster.shifts law (by omega : 0<2*k) hi).1
    unfold Travel.sample Travel.slot
    rw [Nat.mul_succ,Nat.mul_add,show 2*k*(2*t)+2*k*2+2*j=2*k*(2*t)+2*j+2*(2*k) by omega]
    exact propext q

theorem Tracks.keep (tr : Tracks L k N) (law : IsPSet L)
    (lo : 21 ≤ a) (fit : a+2 ≤ N) (mod : a%4=1)
    (bare : ¬earlyFill L k (a+1)) : retained L k a := by
  have hi := tr.high
  have side := tr.side
  have left := tr.low law (by omega : 2≤a) (by omega) (by omega)
  have right := tr.low law (by omega : 2≤a+2) (by omega) (by omega)
  have lit := (tr.top (a+1) (by omega) (by omega) (by omega)).mpr (by omega)
  have on : earlyLower L k (a+1) := by
    by_contra no
    exact bare (alone law (by omega) (by omega) (by omega)
      ((tr.below _ (by omega) (by omega)).mpr (by omega)) no).1
  intro t ht
  rcases lt_trichotomy t (k/3) with lt|eq|gt
  · have p := Counterflow.stay (a:=a-4) law (by omega : 12≤k) (by omega)
      (by omega) (by unfold width fastTime;omega)
      (tr.highBit law (by omega) (by omega) (by omega))
      (fun h => by have := (tr.top _ (by omega) (by omega) (by omega)).mp h; omega)
    rw [show a-4+4=a by omega,show a-4+5=a+1 by omega,show a-4+6=a+2 by omega] at p
    rw [show t=k/3-1 by omega]
    exact p left on lit bare right
  · subst t
    exact ⟨left,on,right⟩
  rw [future law (by omega) (by omega)]
  exact ⟨fun h => by have := (tr.below _ (by omega) (by omega)).mp h;omega,
    (tr.below _ (by omega) (by omega)).mpr (by omega),
    fun h => by have := (tr.below _ (by omega) (by omega)).mp h;omega⟩

theorem Tracks.pair (tr : Tracks L k N) (law : IsPSet L)
    (lo : 21≤a) (fit : a+6≤N) (mod : a%4=1) :
    retained L k a ∨ retained L k (a+4) := by
  have hi := tr.high
  have side := tr.side
  by_cases first : earlyFill L k (a+1)
  · right
    apply tr.keep law (by omega) (by omega) (by omega)
    intro second
    have zero (r) (l : 2≤r) (h : r≤N) (odd : r%2=1) :
        ¬Ends.atHeap L k r := fun u => by have := (tr.below r l h).mp u;omega
    apply Counterflow.separate (a:=a-4) law (by omega : 12≤k) (by omega)
      (by omega) (by unfold width fastTime;omega)
    · exact (tr.top _ (by omega) (by omega) (by omega)).mpr (by omega)
    · exact zero _ (by omega) (by omega) (by omega)
    · exact (tr.below _ (by omega) (by omega)).mpr (by omega)
    · exact zero _ (by omega) (by omega) (by omega)
    · exact zero _ (by omega) (by omega) (by omega)
    · rwa [show a-4+5=a+1 by omega]
    rwa [show a-4+9=a+4+1 by omega]
  exact .inl (tr.keep law lo (by omega) mod first)

#print axioms future
#print axioms Tracks.keep
#print axioms Tracks.pair
end BCert.Row12.Neighbors
