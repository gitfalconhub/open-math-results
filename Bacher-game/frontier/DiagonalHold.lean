import TailEvent

/-!
On the first step on the right side, two odd quotients of the
preceding row force a guard. Further tests read only row i-2.
The sampled bit then agrees exactly with its value at the cut.
-/
namespace BCert.Second.Trace

variable {p : Field} {i x n r k s T : Nat}

theorem diagonal_gates (hk : 5≤k) (_hr : 1≤r) (hs : 1≤s) (eq : r+s=k) :
    let i := 2*k
    let x := atX i (2*s+1) r
    ((x-3)/(i-1))%2=1 ∧ ((x-i-1)/(i-1))%2=1 := by
  let i := 2*k
  let m := i-1
  let x := atX i (2*s+1) r
  have size : 9≤m := by unfold m i;omega
  have big := Nat.mul_le_mul_right (2*s+1) (show 1≤i by unfold i;omega)
  have h : m*(2*s+1)=x-i-1 := by
    unfold m x atX
    rw [Nat.sub_mul,Nat.one_mul]
    unfold i at *
    omega
  have base : x≥i+1 := by
    unfold x atX
    have wide := Nat.mul_le_mul_left i (by omega : 1≤2*s+1)
    omega
  change ((x-3)/m)%2=1 ∧ ((x-i-1)/m)%2=1
  have ar : m+1=i := by unfold m;omega
  rw [quotientBox (b:=2*s+1) (by omega) (by omega : m*(2*s+1)≤x-3) (by omega),
      quotientBox (b:=2*s+1) (by omega) (by omega : m*(2*s+1)≤x-i-1) (by omega)]
  omega

def plain (p : Field) (i x : Nat) :=
  ¬p.E (i-2) (x-1) ∧ Z p (i-2) (x-2)

def entry (p : Field) (i x : Nat) :=
  flank p (i-1) (x-2) ∧ flank p (i-1) (x-i)

theorem spark (l : Laws p) (hi : 6≤i) (hx : 3*i+2≤x)
    (q : ((x-3)/(i-1))%2=1) (z : ((x-i-1)/(i-1))%2=1)
    (a : entry p i x) (e : plain p i x) : p.E (i-1) (x-1) := by
  have u := flank_stop (x:=x-2) l (by omega) (by omega) q a.1
  have v := flank_stop l (by omega) (by omega) z a.2
  apply (l.e (by omega) (by omega)).mpr
  rw [show x-1-(i-1)=x-i by omega]
  exact ⟨e.1,u.1,v.1,fun b => ((gate l (by omega) (by omega)).mp b).1.2 e.2⟩

def lane (p : Field) (i r t T : Nat) :=
  ∀ q, t≤q → q≤T →
    plain p i (atX i q r) ∧ (q%2=1 → p.D (i-2) (atX i q r-2))

theorem lane_shield (l : Laws p) (d : DLaw p) (hi : 6≤i) (hr : 1≤r) (ht : 3≤s)
    (start : lit p i s r) (path : lane p i r s T)
    (n : Nat) (lo : s≤n) (up : n≤T) : Shield p i n r := by
  have ok : later p i s T r := by
    intro j low high bad
    have g := (path j (by omega) high).1
    exact bad.elim g.1 (fun h => h.2 g.2)
  refine ⟨persists l (by omega) hr (by omega) start ok n lo up,?_⟩
  intro odd
  have big := Nat.mul_le_mul_left i (show 3≤n by omega)
  have z : 2*(i-1)+1 < atX i n r-1 := by unfold atX;omega
  exact (odd_shadow l d (by omega) z ((path n lo up).2 odd)).2

theorem lane_equal (l : Laws p) (d : DLaw p) (hi : 6≤i) (hr : 1≤r) (fit : 2*r<i)
    (hs : 1≤s) (start : lit p i (2*s+1) r) (path : lane p i r (2*s+1) T)
    (n : Nat) (lo : s≤n) (endpt : 2*n≤T) :
    band p i (2*n) r ↔ band p i (2*s) r := by
  have eq (q : Nat) (a : 2*s+1≤q) (b : q≤T) :
      band p i q r ↔ ¬band p i (q-1) r := by
    have u := lane_shield l d hi hr (by omega) start path q a b
    refine ⟨?_,freeStep l hi hr fit (by omega) u⟩
    intro y x
    have off := apart l hi hr (by omega : 1≤q-1) x
    rw [Nat.sub_add_cancel (by omega : 1≤q)] at off
    exact off y
  induction lo with
  | refl => exact Iff.rfl
  | @step j bound ih =>
    have good : s≤j := bound
    rw [show 2*j.succ=2*j+2 by omega,eq _ (by omega) (by omega),
        show 2*j+2-1=2*j+1 by omega,eq _ (by omega) (by omega),
        Nat.add_sub_cancel,Classical.not_not]
    exact ih (by omega)

#print axioms diagonal_gates
#print axioms spark
#print axioms lane_shield
#print axioms lane_equal
end BCert.Second.Trace
