import SecondStrip
import LeftLags
import HeapDiagonal

/-! Small crossed positions from the exact game table and
the already verified period. N = 2(k+1). -/
namespace BCert.Row12.SecondStrip
open Triangle
variable {L : Set Pos} {N q i a z : ℕ}

def modulus : ℕ := 931170240
def cells (L : Set Pos) (N : ℕ) : Board where
  E q a z := Row12.E L (N-a) (q*N+z-40)
  H q a z := Row12.H L (N-a) (q*N+z-40)
  D q a z := Row12.D L (N-a) (q*N+z-40)
  smallE i a := Row12.E L i (N-a)
  smallH i a := Row12.H L i (N-a)

def valid (i a : ℕ) : Bool :=
  if tiny i a then
    let b := base i a
    decide (Early.onset i ≤ 744 ∧
      (i%2 ≠ 1 → 0 < b ∧ Early.onset i ≤ b ∧ b ≤ 744 ∧
        2*i ∣ modulus ∧ 2*i ∣ b+a))
  else true

set_option maxHeartbeats 3800000 in
theorem allSmall : BCert.Warm.scan (fun i =>
    BCert.Warm.scan (valid i) 33) 43 = true := by
  decide +kernel

private theorem entry (law : IsPSet L) {x y : ℕ} (px : 0 < x) (py : 0 < y)
    (small : x≤84) (bound : y≤1499) :
    P L x y ↔ Table.bit x y = true :=
  (Warm.nonzero L px py).symm.trans
    (Table.exactBit (Warm.laws law) x y (by omega) bound (.inl small))

theorem supply (law : IsPSet L) (big : 1000 ≤ N) (al : modulus ∣ N)
    (h : tiny i a = true) :
    (E L i (N-a) ↔ tinyE i a = true) ∧
    (H L i (N-a) ↔ tinyH i a = true) := by
  obtain ⟨hi,ui,_,ua⟩ := of_decide_eq_true h
  have pi : 1 ≤ i := hi
  have bound : i ≤ 42 := ui
  have small : a ≤ 32 := ua
  have checks := BCert.Warm.scan_at allSmall (by omega : i < 43)
  have ok := BCert.Warm.scan_at checks (by omega : a < 33)
  unfold valid at ok
  rw [if_pos h] at ok
  obtain ⟨onset,b⟩ := of_decide_eq_true ok
  have limit : Early.onset i ≤ 744 := onset
  unfold tinyE tinyH
  by_cases odd : i%2=1
  · have f := Early.settled law (by omega : 0 < i) (show Early.onset i ≤ N-a by omega)
    rw [Phase,if_pos odd] at f
    have even : N%2=0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 2 ∣ modulus) al)
    rw [if_pos odd,if_pos odd,f.1]
    exact ⟨by simp;omega,iff_of_false f.2.2 (by decide)⟩
  obtain ⟨pos,ready,le,dv,ds⟩ := b odd
  have lo : 0 < base i a := pos
  have ru : base i a ≤ 744 := le
  have md : N-a ≡ base i a [MOD 2*i] := by
    apply Nat.ModEq.add_right_cancel' a
    rw [Nat.sub_add_cancel (show a≤N by omega)]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_trans dv al)).trans
      (Nat.modEq_zero_iff_dvd.mpr ds).symm
  have u := Warm.liftPair law (by omega : 0 < i) ready (show base i a ≤ N-a by omega) md
  rw [if_neg odd,if_neg odd,u.1,u.2,E,H,
    entry law (by omega) (by omega) (by omega) (by omega),
    entry law (by omega) (by omega) (by omega) (by omega)]
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms allSmall
#print axioms supply

end BCert.Row12.SecondStrip
