import RaySum
import Rigidity

/- Two neighboring odd heaps have a child with a fixed 4-period, via
   BCert.Two.tail. Since their sum is divisible by 4, the sum transfer
   applies regardless of which one residue the child occupies. -/
namespace BCert.EvenRay
open Multiset
variable {L : Set Pos} {u v a b T n : ℕ}

private theorem ordered (law : IsPSet L) (pu : 0<u) (lt : u<v) (large : v<T) :
    Law u v T (triple L u v) (triple L u (v-u)) := by
  intro t ht
  rw [options law pu lt (show v<t by omega)]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

private theorem hit (law : IsPSet L) (pu : 0<u) (lt : u<v) (T : ℕ) :
    ∃ t≥T, triple L u v t := by
  classical
  by_contra no
  have forced (t : ℕ) (ht : T+v<t) : triple L u (v-u) t := by
    by_contra empty
    exact no ⟨t,by omega,(options law pu lt (by omega : v<t)).mpr
      ⟨empty,fun y => no ⟨t-u,by omega,y⟩,fun y => no ⟨t-v,by omega,y⟩⟩⟩
  let t := T+v+1
  have ht : T+v<t := by unfold t; omega
  have m : Move ((t+u) ::ₘ (v-u) ::ₘ u ::ₘ 0) (t ::ₘ (v-u) ::ₘ u ::ₘ 0) :=
    ⟨t+u,u,cons_le_cons _ (singleton_le.mpr (by simp)),pu,by omega,
      by rw [if_neg (show t+u≠u by omega),erase_cons_head,Nat.add_sub_cancel]⟩
  exact (law _).mp (forced (t+u) (by omega)) _ m (forced t ht)

/-- For any two unequal fixed heaps, if their Euclidean child already
    repeats by their sum, the parent inherits the sum period. -/
theorem sum_game (law : IsPSet L) (pu : 0<u) (lt : u<v) (large : v<T)
    (clock : Repeats (u+v) T (triple L u (v-u))) :
    Repeats (u+v) (T+v) (triple L u v) := by
  simpa only [max_eq_right lt.le] using sum_period (ordered law pu lt large) clock

/-- Consecutive odd values u and u+2 admit the period 2u+2. -/
theorem consecutive (law : IsPSet L) (odd : u%2=1) :
    Repeats (u+(u+2)) (Two.threshold u+(u+2)) (triple L u (u+2)) := by
  have big : u+2 < Two.threshold u := by
    unfold Two.threshold
    rw [show 2*(u+1)^2=2*(u*u)+4*u+2 by ring]
    omega
  apply sum_game law (by omega) (by omega) big
  intro t ht
  have eq (j : ℕ) : triple L u (u+2-u) j ↔ Two.F L u j := by
    unfold triple Two.F
    rw [show u+2-u=2 by omega,cons_swap 2 u]
  rw [eq,eq,Two.tail law odd (show Two.threshold u≤t+(u+(u+2)) by omega),Two.tail law odd ht]
  omega

private theorem mirror (L : Set Pos) (x y t : ℕ) :
    triple L x y t = triple L y x t := by
  unfold triple
  rw [cons_swap y x]

/-- For an even anchor a=u+v, each residual anchor u or v can use
    a complete occupied column when the two smaller heaps repeat by a. -/
theorem from_sum (law : IsPSet L) (pu : 0<u) (lt : u<v) (size : a=u+v)
    (side : b=u ∨ b=v) (cop : a.Coprime b) (big : a<T)
    (clock : Repeats a T (triple L u v)) :
    Clock a (T+a+(a+b)*a) (triple L a b) := by
  have pb : 0<b := by omega
  have ba : b<a := by omega
  have child (t : ℕ) : triple L b (a-b) t = triple L u v t := by
    rcases side with hb|hb
    · rw [hb,show a-u=v by omega]
    · rw [hb,show a-v=u by omega,mirror L v u]
  have h : Law a b T (triple L a b) (triple L u v) := by
    intro t ht
    rw [mirror L a b,options law pb ba (show a<t by omega),
        child,mirror L a b,mirror L a b]
    exact ⟨fun g => ⟨⟨g.1,g.2.1⟩,g.2.2⟩,fun g => ⟨g.1.1,g.1.2,g.2⟩⟩
  exact occupied h clock (by omega) (by omega) cop (hit law pu lt T)

#print axioms sum_game
#print axioms consecutive
#print axioms from_sum
end BCert.EvenRay
