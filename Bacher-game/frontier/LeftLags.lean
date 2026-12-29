import LeftCertificate
import LeftTable
import SecondGame

/-!
Crossed inputs in the small L-shaped stencil. The aligned large column
is N and the small row is i=a+z-4. Odd i uses only the settled phase.
For even i the first representative at or after Early.onset i is read
from the exact strip, then transported with Warm.liftPair.
-/
namespace BCert.Row12.LeftCertificate

variable {L : Set Pos} {N a z : ℕ}

private def representative (i a : ℕ) :=
  ((Early.onset i + a + 2*i - 1)/(2*i))*(2*i) - a

private def siteTest (a z : ℕ) : Bool :=
  if triangle a z then
    let i := a+z-4
    let v := representative i a
    decide (0 < i ∧ i ≤ 23 ∧ Early.onset i ≤ 980 ∧
      (if i%2=1 then lag a z = (a%2 == 1) ∧ cross a z = false
      else i ≤ 22 ∧ 0 < v ∧ v ≤ 252 ∧ Early.onset i ≤ v ∧
        2*i ∣ 110880 ∧ 2*i ∣ v+a ∧
        Table.bit (2*i) (2*v) = lag a z ∧
        Table.bit (2*i) (2*v+1) = cross a z))
  else true

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem siteTests :
    BCert.Warm.scan (fun a => BCert.Warm.scan (siteTest a) 17) 14 = true := by
  decide +kernel

theorem bounds (h : triangle a z = true) : a < 14 ∧ z < 17 := by
  unfold triangle at h
  split at h <;> simp at h <;> omega

private theorem entry (law : IsPSet L) {x y : ℕ} (px : 0<x) (py : 0<y)
    (small : x≤44) (bound : y≤505) :
    P L x y ↔ Table.bit x y = true :=
  (Warm.nonzero L px py).symm.trans
    (Table.exactBit (Warm.laws law) x y (by omega) bound (.inl small))

/-- Every crossed bit used by the triangular part of the certificate. -/
theorem inputs (law : IsPSet L) (big : 1000 ≤ N) (align : 110880 ∣ N)
    (h : triangle a z = true) :
    (E L (a+z-4) (N-a) ↔ lag a z = true) ∧
    (H L (a+z-4) (N-a) ↔ cross a z = true) := by
  obtain ⟨ha,hz⟩ := bounds h
  have atRow := BCert.Warm.scan_at siteTests ha
  have atSite := BCert.Warm.scan_at atRow hz
  unfold siteTest at atSite
  rw [if_pos h] at atSite
  let i := a+z-4
  let v := representative i a
  change (E L i (N-a) ↔ lag a z = true) ∧ (H L i (N-a) ↔ cross a z = true)
  obtain ⟨pos,_,ready,ok⟩ := of_decide_eq_true atSite
  change Early.onset i ≤ 980 at ready
  by_cases odd : i%2=1
  · rw [if_pos odd] at ok
    have f := Early.settled law pos (show Early.onset i ≤ N-a by omega)
    rw [Phase,if_pos odd] at f
    rw [ok.1,ok.2,f.1]
    have even : N%2=0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 2 ∣ 110880) align)
    exact ⟨by simp; omega, iff_of_false f.2.2 (by decide)⟩
  rw [if_neg odd] at ok
  obtain ⟨small,g,lim,late,dv,ds,e,m⟩ := ok
  have limit : v ≤ 252 := lim
  have md : N-a ≡ v [MOD 2*i] := by
    apply Nat.ModEq.add_right_cancel' a
    rw [Nat.sub_add_cancel (show a ≤ N by omega)]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_trans dv align)).trans
      (Nat.modEq_zero_iff_dvd.mpr ds).symm
  have q := Warm.liftPair law pos late (show v ≤ N-a by omega) md
  rw [q.1,q.2,E,H,
    entry law (by omega) (by omega) (by omega) (by omega),
    entry law (by omega) (by omega) (by omega) (by omega),e,m]
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms inputs
end BCert.Row12.LeftCertificate

