import PinChoice

/-!
A mark gives a test in both directions. The reverse test uses the
small row d and actual last heap 4*k or 4*(k+d). For the center of a
five-mark packet, failure of two inner tests forces an ordinary 01 edge.
-/
namespace BCert.Row12.Falling
open Progression UnitRows
variable {L : Set Pos} {n k d u y : ℕ}

theorem late_bit (law : IsPSet L) (hd : 0 < d) (ready : T (2*d) ≤ 2*y) :
    E L (2*d) (2*y) ↔ Probe L 1 d y := by
  have repeat' (t : ℕ) :
      E L (2*d) (2*y+2*(2*d)*t) ↔ E L (2*d) (2*y) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact (shifts law (by omega) (by omega : T (2*d) ≤ 2*y+2*(2*d)*t)).1.trans ih
  rw [← Travel.sample_final, Travel.sample,
    show Travel.slot d (d+1) y=2*y+2*(2*d)*(d+1) by unfold Travel.slot;ring]
  exact (repeat' _).symm

/-- Compare the transposed small-row reading with the parity of the site. -/
theorem transposed_test (law : IsPSet L) (m : Marked L k d)
    (ready : T (2*d) ≤ 2*k) :
    Accept d (4*(if d%2=0 then k+d else k)) ↔ ¬(Probe L 1 d k ↔ d%2=0) := by
  obtain ⟨hd,dk,_,mk⟩ := m
  rw [PairWindow.swap] at mk
  unfold Accept
  by_cases par : d%2=0
  · have off : PairWindow.pair d k ∉ L := fun h => by have := mk.mp h;omega
    obtain ⟨a,b⟩ := toggle law hd (by omega : 0 < k)
    rw [if_pos par,Row12.joint_iff law hd (by omega),
      late_bit law hd (by omega : T (2*d)≤2*(k+d)),a,b,and_iff_right off,
      iff_true_intro par,iff_true]
  have yes := mk.mpr (by omega)
  rw [if_neg par,Row12.joint_iff law hd dk,late_bit law hd ready,
    and_iff_right yes,iff_false_intro par,iff_false,not_not]

theorem Packet.earlier_ready (p : Packet u n) (h : 2*n-2 ≤ d) (a : d ≤ 2*n+1) :
    T (2*d) ≤ 4*u := by
  have small := p.small
  have sz := p.size
  have parity := p.odd
  have mult := Nat.mul_le_mul (show 2*d ≤ 2*(2*n-2)+20 by omega)
    (show 2*d+2 ≤ 2*(2*n-2)+20 by omega)
  rw [sq] at small
  rw [Nat.mul_add,Nat.mul_two] at mult
  unfold T
  rw [if_neg (by omega),sq]
  omega

/-- An explicit new candidate at each of the four marked small rows. -/
theorem Packet.transpose (p : Packet u n) (law : IsPSet L)
    (h : 2*n-2 ≤ d) (a : d ≤ 2*n+1) :
    Accept d (4*(if d%2=0 then 2*u+1+d else 2*u+1)) ↔
      ¬(Probe L 1 d (2*u+1) ↔ d%2=0) := by
  have := p.size
  have m := (p.outside (d-(2*n-2)) (by omega)).read law (by omega)
  rw [Nat.add_sub_of_le h] at m
  exact transposed_test law m (by have := p.earlier_ready h a;omega)

theorem Packet.left_test (p : Packet u n) (law : IsPSet L) :
    Accept (2*n) (4*(2*u)) ↔ Probe L 1 (2*n) (2*u) := by
  have hn := p.size
  have bound := p.middle.2.1
  have pair : PairWindow.pair n u ∈ L := by
    rw [PairWindow.swap]
    exact (p.middle.read law p.upper).2.2.2.mpr p.odd
  have pp : PairWindow.pair (2*n) (2*u) ∈ L :=
    (BacherScaling.scale_iff (by decide : 0<2) law (PairWindow.pair n u)).mpr pair
  have ready := p.earlier_ready (d:=2*n) (by omega) (by omega)
  rw [Accept,Row12.joint_iff law (by omega : 0 < 2*n) (by omega : 2*n<2*u),
    and_iff_right pp,late_bit law (by omega) (by omega)]

theorem Packet.right_test (p : Packet u n) (law : IsPSet L) :
    Accept (2*n) (4*(2*u+1+2*n)) ↔ ¬Probe L 1 (2*n) (2*u+1) := by
  have q := p.transpose (d:=2*n) law (by omega) (by omega)
  have e : (2*n)%2=0 := by omega
  rwa [if_pos e,iff_true_intro e,iff_true] at q

theorem Packet.no_inner_iff_rise (p : Packet u n) (law : IsPSet L) :
    (¬Accept (2*n) (4*(2*u)) ∧ ¬Accept (2*n) (4*(2*u+1+2*n))) ↔
    (¬Probe L 1 (2*n) (2*u) ∧ Probe L 1 (2*n) (2*u+1)) := by
  rw [p.left_test law,p.right_test law,not_not]

#print axioms late_bit
#print axioms transposed_test
#print axioms Packet.transpose
#print axioms Packet.no_inner_iff_rise
end BCert.Row12.Falling
