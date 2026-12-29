import LeftCertificate
import LeftTable
import SecondGame

/-!
A second obstruction in the same coordinates as LeftCertificate.lean.
The triangle and observation stencils here are rectangles. A local search
suggested the implication from site six to site seven. The kernel
deductions below come from an independent encoding of the four rules.
-/

namespace BCert.Row12.LeftCertificate.High

def triangle (a z : Nat) : Bool :=
  2 ≤ a && a ≤ 8 && 12 ≤ z && z ≤ 19

def closed (a z : Nat) : Bool :=
  2 ≤ a && a ≤ 8 && 7 ≤ z && z ≤ 14

def special (a z : Nat) : Bool :=
  a == 2 || (a == 4 && z == 18) || (a == 6 && 16 ≤ z)

def lag (a z : Nat) : Bool :=
  z % 2 == 0 && (a % 2 == 1 || special a z)

def cross (a z : Nat) : Bool :=
  a % 2 == 0 && z % 2 == 0 && !(special a z)

structure Laws (p : Field) : Prop where
  ordinary : ∀ a z, triangle a z = true →
    (if lag a z then ¬p.E a z else
      (p.E a z ↔ ¬p.E (a+1) z ∧ ¬p.E a (z-1) ∧ ¬p.H a (z-1)))
  mixed : ∀ a z, triangle a z = true →
    (p.H a z ↔ ¬p.D (a+1) z ∧ ¬p.H (a+1) z ∧ ¬p.H a (z-1) ∧ ¬p.E a z)
  diagonal : ∀ a z, triangle a z = true →
    (if cross a z then ¬p.D a z else
      (p.D a z ↔ ¬p.D (a+1) z ∧ ¬p.D a (z-1) ∧ ¬p.H a z))
  observation : ∀ a z, closed a z = true →
    (p.T a z ↔ ¬p.T (a+1) z ∧ ¬p.T a (z-1) ∧ ¬p.E a (z+a))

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
    BCert.Warm.scan (fun a => BCert.Warm.scan (siteTest a) 20) 9 = true := by
  decide +kernel

theorem bounds (h : triangle a z = true) : a < 9 ∧ z < 20 := by
  simp [triangle] at h
  omega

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

/- The following certificate uses direct propositional deductions. -/
private structure Blocked (p : Field) : Prop extends Laws p where
  left : p.T 2 12
  gap : ¬p.T 2 14

variable {p : Field}

private theorem D8_14 (w : Blocked p) : ¬p.D 8 14 :=
  w.diagonal 8 14 rfl
private theorem E8_15 (w : Blocked p) : p.E 8 15 ↔ ¬p.E 9 15 ∧ ¬p.E 8 14 ∧ ¬p.H 8 14 :=
  w.ordinary 8 15 rfl
private theorem D8_18 (w : Blocked p) : ¬p.D 8 18 :=
  w.diagonal 8 18 rfl
private theorem E8_19 (w : Blocked p) : p.E 8 19 ↔ ¬p.E 9 19 ∧ ¬p.E 8 18 ∧ ¬p.H 8 18 :=
  w.ordinary 8 19 rfl
private theorem D7_13 (w : Blocked p) : p.D 7 13 ↔ ¬p.D 8 13 ∧ ¬p.D 7 12 ∧ ¬p.H 7 13 :=
  w.diagonal 7 13 rfl
private theorem E7_14 (w : Blocked p) : ¬p.E 7 14 :=
  w.ordinary 7 14 rfl
private theorem H7_14 (w : Blocked p) : p.H 7 14 ↔ ¬p.D 8 14 ∧ ¬p.H 8 14 ∧ ¬p.H 7 13 ∧ ¬p.E 7 14 :=
  w.mixed 7 14 rfl
private theorem D7_14 (w : Blocked p) : p.D 7 14 ↔ ¬p.D 8 14 ∧ ¬p.D 7 13 ∧ ¬p.H 7 14 :=
  w.diagonal 7 14 rfl
private theorem E7_15 (w : Blocked p) : p.E 7 15 ↔ ¬p.E 8 15 ∧ ¬p.E 7 14 ∧ ¬p.H 7 14 :=
  w.ordinary 7 15 rfl
private theorem E7_16 (w : Blocked p) : ¬p.E 7 16 :=
  w.ordinary 7 16 rfl
private theorem E7_17 (w : Blocked p) : p.E 7 17 ↔ ¬p.E 8 17 ∧ ¬p.E 7 16 ∧ ¬p.H 7 16 :=
  w.ordinary 7 17 rfl
private theorem D7_17 (w : Blocked p) : p.D 7 17 ↔ ¬p.D 8 17 ∧ ¬p.D 7 16 ∧ ¬p.H 7 17 :=
  w.diagonal 7 17 rfl
private theorem E7_18 (w : Blocked p) : ¬p.E 7 18 :=
  w.ordinary 7 18 rfl
private theorem H7_18 (w : Blocked p) : p.H 7 18 ↔ ¬p.D 8 18 ∧ ¬p.H 8 18 ∧ ¬p.H 7 17 ∧ ¬p.E 7 18 :=
  w.mixed 7 18 rfl
private theorem D7_18 (w : Blocked p) : p.D 7 18 ↔ ¬p.D 8 18 ∧ ¬p.D 7 17 ∧ ¬p.H 7 18 :=
  w.diagonal 7 18 rfl
private theorem E7_19 (w : Blocked p) : p.E 7 19 ↔ ¬p.E 8 19 ∧ ¬p.E 7 18 ∧ ¬p.H 7 18 :=
  w.ordinary 7 19 rfl
private theorem E6_14 (w : Blocked p) : p.E 6 14 ↔ ¬p.E 7 14 ∧ ¬p.E 6 13 ∧ ¬p.H 6 13 :=
  w.ordinary 6 14 rfl
private theorem H6_14 (w : Blocked p) : p.H 6 14 ↔ ¬p.D 7 14 ∧ ¬p.H 7 14 ∧ ¬p.H 6 13 ∧ ¬p.E 6 14 :=
  w.mixed 6 14 rfl
private theorem D6_14 (w : Blocked p) : ¬p.D 6 14 :=
  w.diagonal 6 14 rfl
private theorem E6_16 (w : Blocked p) : ¬p.E 6 16 :=
  w.ordinary 6 16 rfl
private theorem H6_16 (w : Blocked p) : p.H 6 16 ↔ ¬p.D 7 16 ∧ ¬p.H 7 16 ∧ ¬p.H 6 15 ∧ ¬p.E 6 16 :=
  w.mixed 6 16 rfl
private theorem E6_17 (w : Blocked p) : p.E 6 17 ↔ ¬p.E 7 17 ∧ ¬p.E 6 16 ∧ ¬p.H 6 16 :=
  w.ordinary 6 17 rfl
private theorem E6_18 (w : Blocked p) : ¬p.E 6 18 :=
  w.ordinary 6 18 rfl
private theorem H6_18 (w : Blocked p) : p.H 6 18 ↔ ¬p.D 7 18 ∧ ¬p.H 7 18 ∧ ¬p.H 6 17 ∧ ¬p.E 6 18 :=
  w.mixed 6 18 rfl
private theorem E6_19 (w : Blocked p) : p.E 6 19 ↔ ¬p.E 7 19 ∧ ¬p.E 6 18 ∧ ¬p.H 6 18 :=
  w.ordinary 6 19 rfl
private theorem D5_13 (w : Blocked p) : p.D 5 13 ↔ ¬p.D 6 13 ∧ ¬p.D 5 12 ∧ ¬p.H 5 13 :=
  w.diagonal 5 13 rfl
private theorem E5_14 (w : Blocked p) : ¬p.E 5 14 :=
  w.ordinary 5 14 rfl
private theorem H5_14 (w : Blocked p) : p.H 5 14 ↔ ¬p.D 6 14 ∧ ¬p.H 6 14 ∧ ¬p.H 5 13 ∧ ¬p.E 5 14 :=
  w.mixed 5 14 rfl
private theorem D5_14 (w : Blocked p) : p.D 5 14 ↔ ¬p.D 6 14 ∧ ¬p.D 5 13 ∧ ¬p.H 5 14 :=
  w.diagonal 5 14 rfl
private theorem E5_15 (w : Blocked p) : p.E 5 15 ↔ ¬p.E 6 15 ∧ ¬p.E 5 14 ∧ ¬p.H 5 14 :=
  w.ordinary 5 15 rfl
private theorem H5_15 (w : Blocked p) : p.H 5 15 ↔ ¬p.D 6 15 ∧ ¬p.H 6 15 ∧ ¬p.H 5 14 ∧ ¬p.E 5 15 :=
  w.mixed 5 15 rfl
private theorem D5_15 (w : Blocked p) : p.D 5 15 ↔ ¬p.D 6 15 ∧ ¬p.D 5 14 ∧ ¬p.H 5 15 :=
  w.diagonal 5 15 rfl
private theorem E5_16 (w : Blocked p) : ¬p.E 5 16 :=
  w.ordinary 5 16 rfl
private theorem H5_16 (w : Blocked p) : p.H 5 16 ↔ ¬p.D 6 16 ∧ ¬p.H 6 16 ∧ ¬p.H 5 15 ∧ ¬p.E 5 16 :=
  w.mixed 5 16 rfl
private theorem E5_17 (w : Blocked p) : p.E 5 17 ↔ ¬p.E 6 17 ∧ ¬p.E 5 16 ∧ ¬p.H 5 16 :=
  w.ordinary 5 17 rfl
private theorem E5_18 (w : Blocked p) : ¬p.E 5 18 :=
  w.ordinary 5 18 rfl
private theorem D4_12 (w : Blocked p) : ¬p.D 4 12 :=
  w.diagonal 4 12 rfl
private theorem H4_13 (w : Blocked p) : p.H 4 13 ↔ ¬p.D 5 13 ∧ ¬p.H 5 13 ∧ ¬p.H 4 12 ∧ ¬p.E 4 13 :=
  w.mixed 4 13 rfl
private theorem D4_13 (w : Blocked p) : p.D 4 13 ↔ ¬p.D 5 13 ∧ ¬p.D 4 12 ∧ ¬p.H 4 13 :=
  w.diagonal 4 13 rfl
private theorem E4_14 (w : Blocked p) : p.E 4 14 ↔ ¬p.E 5 14 ∧ ¬p.E 4 13 ∧ ¬p.H 4 13 :=
  w.ordinary 4 14 rfl
private theorem H4_14 (w : Blocked p) : p.H 4 14 ↔ ¬p.D 5 14 ∧ ¬p.H 5 14 ∧ ¬p.H 4 13 ∧ ¬p.E 4 14 :=
  w.mixed 4 14 rfl
private theorem D4_14 (w : Blocked p) : ¬p.D 4 14 :=
  w.diagonal 4 14 rfl
private theorem E4_15 (w : Blocked p) : p.E 4 15 ↔ ¬p.E 5 15 ∧ ¬p.E 4 14 ∧ ¬p.H 4 14 :=
  w.ordinary 4 15 rfl
private theorem H4_15 (w : Blocked p) : p.H 4 15 ↔ ¬p.D 5 15 ∧ ¬p.H 5 15 ∧ ¬p.H 4 14 ∧ ¬p.E 4 15 :=
  w.mixed 4 15 rfl
private theorem E4_16 (w : Blocked p) : p.E 4 16 ↔ ¬p.E 5 16 ∧ ¬p.E 4 15 ∧ ¬p.H 4 15 :=
  w.ordinary 4 16 rfl
private theorem E4_17 (w : Blocked p) : p.E 4 17 ↔ ¬p.E 5 17 ∧ ¬p.E 4 16 ∧ ¬p.H 4 16 :=
  w.ordinary 4 17 rfl
private theorem E3_12 (w : Blocked p) : ¬p.E 3 12 :=
  w.ordinary 3 12 rfl
private theorem E3_13 (w : Blocked p) : p.E 3 13 ↔ ¬p.E 4 13 ∧ ¬p.E 3 12 ∧ ¬p.H 3 12 :=
  w.ordinary 3 13 rfl
private theorem H3_13 (w : Blocked p) : p.H 3 13 ↔ ¬p.D 4 13 ∧ ¬p.H 4 13 ∧ ¬p.H 3 12 ∧ ¬p.E 3 13 :=
  w.mixed 3 13 rfl
private theorem E3_14 (w : Blocked p) : ¬p.E 3 14 :=
  w.ordinary 3 14 rfl
private theorem H3_14 (w : Blocked p) : p.H 3 14 ↔ ¬p.D 4 14 ∧ ¬p.H 4 14 ∧ ¬p.H 3 13 ∧ ¬p.E 3 14 :=
  w.mixed 3 14 rfl
private theorem E3_15 (w : Blocked p) : p.E 3 15 ↔ ¬p.E 4 15 ∧ ¬p.E 3 14 ∧ ¬p.H 3 14 :=
  w.ordinary 3 15 rfl
private theorem E3_16 (w : Blocked p) : ¬p.E 3 16 :=
  w.ordinary 3 16 rfl
private theorem H3_16 (w : Blocked p) : p.H 3 16 ↔ ¬p.D 4 16 ∧ ¬p.H 4 16 ∧ ¬p.H 3 15 ∧ ¬p.E 3 16 :=
  w.mixed 3 16 rfl
private theorem E3_17 (w : Blocked p) : p.E 3 17 ↔ ¬p.E 4 17 ∧ ¬p.E 3 16 ∧ ¬p.H 3 16 :=
  w.ordinary 3 17 rfl
private theorem E2_16 (w : Blocked p) : ¬p.E 2 16 :=
  w.ordinary 2 16 rfl
private theorem T8_9 (w : Blocked p) : p.T 8 9 ↔ ¬p.T 9 9 ∧ ¬p.T 8 8 ∧ ¬p.E 8 17 :=
  w.observation 8 9 rfl
private theorem T7_8 (w : Blocked p) : p.T 7 8 ↔ ¬p.T 8 8 ∧ ¬p.T 7 7 ∧ ¬p.E 7 15 :=
  w.observation 7 8 rfl
private theorem T7_9 (w : Blocked p) : p.T 7 9 ↔ ¬p.T 8 9 ∧ ¬p.T 7 8 ∧ ¬p.E 7 16 :=
  w.observation 7 9 rfl
private theorem T7_10 (w : Blocked p) : p.T 7 10 ↔ ¬p.T 8 10 ∧ ¬p.T 7 9 ∧ ¬p.E 7 17 :=
  w.observation 7 10 rfl
private theorem T7_12 (w : Blocked p) : p.T 7 12 ↔ ¬p.T 8 12 ∧ ¬p.T 7 11 ∧ ¬p.E 7 19 :=
  w.observation 7 12 rfl
private theorem T6_7 (w : Blocked p) : p.T 6 7 ↔ ¬p.T 7 7 ∧ ¬p.T 6 6 ∧ ¬p.E 6 13 :=
  w.observation 6 7 rfl
private theorem T6_8 (w : Blocked p) : p.T 6 8 ↔ ¬p.T 7 8 ∧ ¬p.T 6 7 ∧ ¬p.E 6 14 :=
  w.observation 6 8 rfl
private theorem T6_9 (w : Blocked p) : p.T 6 9 ↔ ¬p.T 7 9 ∧ ¬p.T 6 8 ∧ ¬p.E 6 15 :=
  w.observation 6 9 rfl
private theorem T6_10 (w : Blocked p) : p.T 6 10 ↔ ¬p.T 7 10 ∧ ¬p.T 6 9 ∧ ¬p.E 6 16 :=
  w.observation 6 10 rfl
private theorem T6_11 (w : Blocked p) : p.T 6 11 ↔ ¬p.T 7 11 ∧ ¬p.T 6 10 ∧ ¬p.E 6 17 :=
  w.observation 6 11 rfl
private theorem T6_12 (w : Blocked p) : p.T 6 12 ↔ ¬p.T 7 12 ∧ ¬p.T 6 11 ∧ ¬p.E 6 18 :=
  w.observation 6 12 rfl
private theorem T6_13 (w : Blocked p) : p.T 6 13 ↔ ¬p.T 7 13 ∧ ¬p.T 6 12 ∧ ¬p.E 6 19 :=
  w.observation 6 13 rfl
private theorem T5_8 (w : Blocked p) : p.T 5 8 ↔ ¬p.T 6 8 ∧ ¬p.T 5 7 ∧ ¬p.E 5 13 :=
  w.observation 5 8 rfl
private theorem T5_9 (w : Blocked p) : p.T 5 9 ↔ ¬p.T 6 9 ∧ ¬p.T 5 8 ∧ ¬p.E 5 14 :=
  w.observation 5 9 rfl
private theorem T5_10 (w : Blocked p) : p.T 5 10 ↔ ¬p.T 6 10 ∧ ¬p.T 5 9 ∧ ¬p.E 5 15 :=
  w.observation 5 10 rfl
private theorem T5_11 (w : Blocked p) : p.T 5 11 ↔ ¬p.T 6 11 ∧ ¬p.T 5 10 ∧ ¬p.E 5 16 :=
  w.observation 5 11 rfl
private theorem T5_12 (w : Blocked p) : p.T 5 12 ↔ ¬p.T 6 12 ∧ ¬p.T 5 11 ∧ ¬p.E 5 17 :=
  w.observation 5 12 rfl
private theorem T5_13 (w : Blocked p) : p.T 5 13 ↔ ¬p.T 6 13 ∧ ¬p.T 5 12 ∧ ¬p.E 5 18 :=
  w.observation 5 13 rfl
private theorem T4_10 (w : Blocked p) : p.T 4 10 ↔ ¬p.T 5 10 ∧ ¬p.T 4 9 ∧ ¬p.E 4 14 :=
  w.observation 4 10 rfl
private theorem T4_11 (w : Blocked p) : p.T 4 11 ↔ ¬p.T 5 11 ∧ ¬p.T 4 10 ∧ ¬p.E 4 15 :=
  w.observation 4 11 rfl
private theorem T4_12 (w : Blocked p) : p.T 4 12 ↔ ¬p.T 5 12 ∧ ¬p.T 4 11 ∧ ¬p.E 4 16 :=
  w.observation 4 12 rfl
private theorem T4_13 (w : Blocked p) : p.T 4 13 ↔ ¬p.T 5 13 ∧ ¬p.T 4 12 ∧ ¬p.E 4 17 :=
  w.observation 4 13 rfl
private theorem T3_11 (w : Blocked p) : p.T 3 11 ↔ ¬p.T 4 11 ∧ ¬p.T 3 10 ∧ ¬p.E 3 14 :=
  w.observation 3 11 rfl
private theorem T3_12 (w : Blocked p) : p.T 3 12 ↔ ¬p.T 4 12 ∧ ¬p.T 3 11 ∧ ¬p.E 3 15 :=
  w.observation 3 12 rfl
private theorem T3_13 (w : Blocked p) : p.T 3 13 ↔ ¬p.T 4 13 ∧ ¬p.T 3 12 ∧ ¬p.E 3 16 :=
  w.observation 3 13 rfl
private theorem T3_14 (w : Blocked p) : p.T 3 14 ↔ ¬p.T 4 14 ∧ ¬p.T 3 13 ∧ ¬p.E 3 17 :=
  w.observation 3 14 rfl
private theorem T2_12 (w : Blocked p) : p.T 2 12 ↔ ¬p.T 3 12 ∧ ¬p.T 2 11 ∧ ¬p.E 2 14 :=
  w.observation 2 12 rfl
private theorem T2_13 (w : Blocked p) : p.T 2 13 ↔ ¬p.T 3 13 ∧ ¬p.T 2 12 ∧ ¬p.E 2 15 :=
  w.observation 2 13 rfl
private theorem T2_14 (w : Blocked p) : p.T 2 14 ↔ ¬p.T 3 14 ∧ ¬p.T 2 13 ∧ ¬p.E 2 16 :=
  w.observation 2 14 rfl

private theorem s109 (w : Blocked p) : ¬p.H 7 14 → ¬p.H 8 14 → ¬p.H 7 13 → False :=
  fun a0 a1 a2 =>
  a0 ((H7_14 w).mpr ⟨(D8_14 w), a1, a2, (E7_14 w)⟩)

private theorem s110 (w : Blocked p) : ¬p.D 7 14 → ¬p.D 7 13 → ¬p.H 7 14 → False :=
  fun a0 a1 a2 =>
  a0 ((D7_14 w).mpr ⟨(D8_14 w), a1, a2⟩)

private theorem s111 (w : Blocked p) : ¬p.E 7 15 → ¬p.E 8 15 → ¬p.H 7 14 → False :=
  fun a0 a1 a2 =>
  a0 ((E7_15 w).mpr ⟨a1, (E7_14 w), a2⟩)

private theorem s112 (w : Blocked p) : ¬p.E 7 17 → ¬p.E 8 17 → ¬p.H 7 16 → False :=
  fun a0 a1 a2 =>
  a0 ((E7_17 w).mpr ⟨a1, (E7_16 w), a2⟩)

private theorem s113 (w : Blocked p) : ¬p.H 7 18 → ¬p.H 8 18 → ¬p.H 7 17 → False :=
  fun a0 a1 a2 =>
  a0 ((H7_18 w).mpr ⟨(D8_18 w), a1, a2, (E7_18 w)⟩)

private theorem s114 (w : Blocked p) : ¬p.D 7 18 → ¬p.D 7 17 → ¬p.H 7 18 → False :=
  fun a0 a1 a2 =>
  a0 ((D7_18 w).mpr ⟨(D8_18 w), a1, a2⟩)

private theorem s115 (w : Blocked p) : ¬p.E 7 19 → ¬p.E 8 19 → ¬p.H 7 18 → False :=
  fun a0 a1 a2 =>
  a0 ((E7_19 w).mpr ⟨a1, (E7_18 w), a2⟩)

private theorem s116 (w : Blocked p) : ¬p.E 6 14 → ¬p.E 6 13 → ¬p.H 6 13 → False :=
  fun a0 a1 a2 =>
  a0 ((E6_14 w).mpr ⟨(E7_14 w), a1, a2⟩)

private theorem s117 (w : Blocked p) : ¬p.E 6 17 → ¬p.E 7 17 → ¬p.H 6 16 → False :=
  fun a0 a1 a2 =>
  a0 ((E6_17 w).mpr ⟨a1, (E6_16 w), a2⟩)

private theorem s118 (w : Blocked p) : ¬p.E 6 19 → ¬p.E 7 19 → ¬p.H 6 18 → False :=
  fun a0 a1 a2 =>
  a0 ((E6_19 w).mpr ⟨a1, (E6_18 w), a2⟩)

private theorem s119 (w : Blocked p) : ¬p.H 5 14 → ¬p.H 6 14 → ¬p.H 5 13 → False :=
  fun a0 a1 a2 =>
  a0 ((H5_14 w).mpr ⟨(D6_14 w), a1, a2, (E5_14 w)⟩)

private theorem s120 (w : Blocked p) : ¬p.D 5 14 → ¬p.D 5 13 → ¬p.H 5 14 → False :=
  fun a0 a1 a2 =>
  a0 ((D5_14 w).mpr ⟨(D6_14 w), a1, a2⟩)

private theorem s121 (w : Blocked p) : ¬p.E 5 17 → ¬p.E 6 17 → ¬p.H 5 16 → False :=
  fun a0 a1 a2 =>
  a0 ((E5_17 w).mpr ⟨a1, (E5_16 w), a2⟩)

private theorem s122 (w : Blocked p) : ¬p.D 4 13 → ¬p.D 5 13 → ¬p.H 4 13 → False :=
  fun a0 a1 a2 =>
  a0 ((D4_13 w).mpr ⟨a1, (D4_12 w), a2⟩)

private theorem s123 (w : Blocked p) : ¬p.E 3 13 → ¬p.E 4 13 → ¬p.H 3 12 → False :=
  fun a0 a1 a2 =>
  a0 ((E3_13 w).mpr ⟨a1, (E3_12 w), a2⟩)

private theorem s124 (w : Blocked p) : ¬p.H 3 14 → ¬p.H 4 14 → ¬p.H 3 13 → False :=
  fun a0 a1 a2 =>
  a0 ((H3_14 w).mpr ⟨(D4_14 w), a1, a2, (E3_14 w)⟩)

private theorem s125 (w : Blocked p) : ¬p.E 3 17 → ¬p.E 4 17 → ¬p.H 3 16 → False :=
  fun a0 a1 a2 =>
  a0 ((E3_17 w).mpr ⟨a1, (E3_16 w), a2⟩)

private theorem s126 (w : Blocked p) : ¬p.T 7 9 → ¬p.T 8 9 → ¬p.T 7 8 → False :=
  fun a0 a1 a2 =>
  a0 ((T7_9 w).mpr ⟨a1, a2, (E7_16 w)⟩)

private theorem s127 (w : Blocked p) : ¬p.T 6 10 → ¬p.T 7 10 → ¬p.T 6 9 → False :=
  fun a0 a1 a2 =>
  a0 ((T6_10 w).mpr ⟨a1, a2, (E6_16 w)⟩)

private theorem s128 (w : Blocked p) : ¬p.T 6 12 → ¬p.T 7 12 → ¬p.T 6 11 → False :=
  fun a0 a1 a2 =>
  a0 ((T6_12 w).mpr ⟨a1, a2, (E6_18 w)⟩)

private theorem s129 (w : Blocked p) : ¬p.T 5 9 → ¬p.T 6 9 → ¬p.T 5 8 → False :=
  fun a0 a1 a2 =>
  a0 ((T5_9 w).mpr ⟨a1, a2, (E5_14 w)⟩)

private theorem s130 (w : Blocked p) : ¬p.T 5 11 → ¬p.T 6 11 → ¬p.T 5 10 → False :=
  fun a0 a1 a2 =>
  a0 ((T5_11 w).mpr ⟨a1, a2, (E5_16 w)⟩)

private theorem s131 (w : Blocked p) : ¬p.T 5 13 → ¬p.T 6 13 → ¬p.T 5 12 → False :=
  fun a0 a1 a2 =>
  a0 ((T5_13 w).mpr ⟨a1, a2, (E5_18 w)⟩)

private theorem s132 (w : Blocked p) : ¬p.T 3 13 → ¬p.T 4 13 → ¬p.T 3 12 → False :=
  fun a0 a1 a2 =>
  a0 ((T3_13 w).mpr ⟨a1, a2, (E3_16 w)⟩)

private theorem s133 (w : Blocked p) : ¬p.T 2 14 → ¬p.T 3 14 → ¬p.T 2 13 → False :=
  fun a0 a1 a2 =>
  a0 ((T2_14 w).mpr ⟨a1, a2, (E2_16 w)⟩)

private theorem s134 (w : Blocked p) : p.T 3 12 → False :=
  fun a0 =>
  ((T2_12 w).mp w.left).1 a0

private theorem s135 (w : Blocked p) : p.T 2 13 → False :=
  fun a0 =>
  ((T2_13 w).mp a0).2.1 w.left

private theorem s136 (w : Blocked p) : ¬p.T 3 14 → False :=
  fun a0 =>
  have v1 : ¬p.T 2 13 := fun h => s135 w h
  s133 w w.gap a0 v1

private theorem s137 (w : Blocked p) : p.T 3 13 → False :=
  fun a0 =>
  have v0 : p.T 3 14 := Classical.byContradiction (fun h => s136 w h)
  ((T3_14 w).mp v0).2.1 a0

private theorem s138 (w : Blocked p) : p.E 3 17 → False :=
  fun a0 =>
  have v0 : p.T 3 14 := Classical.byContradiction (fun h => s136 w h)
  ((T3_14 w).mp v0).2.2 a0

private theorem s139 (w : Blocked p) : ¬p.T 4 13 → False :=
  fun a0 =>
  have v0 : ¬p.T 3 13 := fun h => s137 w h
  have v1 : ¬p.T 3 12 := fun h => s134 w h
  s132 w v0 a0 v1

private theorem s140 (w : Blocked p) : p.T 5 13 → False :=
  fun a0 =>
  have v0 : p.T 4 13 := Classical.byContradiction (fun h => s139 w h)
  ((T4_13 w).mp v0).1 a0

private theorem s141 (w : Blocked p) : p.T 4 12 → False :=
  fun a0 =>
  have v0 : p.T 4 13 := Classical.byContradiction (fun h => s139 w h)
  ((T4_13 w).mp v0).2.1 a0

private theorem s142 (w : Blocked p) : p.E 4 17 → False :=
  fun a0 =>
  have v0 : p.T 4 13 := Classical.byContradiction (fun h => s139 w h)
  ((T4_13 w).mp v0).2.2 a0

private theorem s143 (w : Blocked p) : ¬p.H 3 16 → False :=
  fun a0 =>
  have v0 : ¬p.E 4 17 := fun h => s142 w h
  have v1 : ¬p.E 3 17 := fun h => s138 w h
  s125 w v1 v0 a0

private theorem s144 (w : Blocked p) : p.H 4 16 → False :=
  fun a0 =>
  have v0 : p.H 3 16 := Classical.byContradiction (fun h => s143 w h)
  ((H3_16 w).mp v0).2.1 a0

private theorem s145 (w : Blocked p) : ¬p.E 7 19 → ¬p.E 6 19 → False :=
  fun a0 a1 =>
  have v0 : p.H 6 18 := Classical.byContradiction (fun h => s118 w a1 a0 h)
  have v1 : ¬p.D 7 18 := fun h => ((H6_18 w).mp v0).1 h
  have v2 : ¬p.H 7 18 := fun h => ((H6_18 w).mp v0).2.1 h
  have v3 : p.E 8 19 := Classical.byContradiction (fun h => s115 w a0 h v2)
  have v4 : p.D 7 17 := Classical.byContradiction (fun h => s114 w v1 h v2)
  have v5 : ¬p.H 8 18 := fun h => ((E8_19 w).mp v3).2.2 h
  have v6 : ¬p.H 7 17 := fun h => ((D7_17 w).mp v4).2.2 h
  s113 w v2 v5 v6

private theorem s146 (w : Blocked p) : p.H 6 14 → ¬p.E 6 13 → False :=
  fun a0 a1 =>
  have v0 : ¬p.H 6 13 := fun h => ((H6_14 w).mp a0).2.2.1 h
  have v1 : ¬p.E 6 14 := fun h => ((H6_14 w).mp a0).2.2.2 h
  s116 w v1 a1 v0

private theorem s147 (w : Blocked p) : p.D 5 14 → ¬p.H 5 15 → ¬p.H 4 15 → ¬p.E 4 15 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : ¬p.D 5 15 := fun h => ((D5_15 w).mp h).2.1 a0
  have v1 : ¬p.H 4 14 := fun h => ((H4_14 w).mp h).1 a0
  a2 ((H4_15 w).mpr ⟨v0, a1, v1, a3⟩)

private theorem s148 (w : Blocked p) : p.T 5 12 → ¬p.T 5 10 → False :=
  fun a0 a1 =>
  have v0 : ¬p.H 4 16 := fun h => s144 w h
  have v1 : ¬p.E 4 17 := fun h => s142 w h
  have v2 : ¬p.T 5 11 := fun h => ((T5_12 w).mp a0).2.1 h
  have v3 : ¬p.E 5 17 := fun h => ((T5_12 w).mp a0).2.2 h
  have v4 : p.T 6 11 := Classical.byContradiction (fun h => s130 w v2 h a1)
  have v5 : p.E 4 16 := Classical.byContradiction (fun h => v1 ((E4_17 w).mpr ⟨v3, h, v0⟩))
  have v6 : ¬p.T 6 10 := fun h => ((T6_11 w).mp v4).2.1 h
  have v7 : ¬p.E 6 17 := fun h => ((T6_11 w).mp v4).2.2 h
  have v8 : ¬p.E 4 15 := fun h => ((E4_16 w).mp v5).2.1 h
  have v9 : ¬p.H 4 15 := fun h => ((E4_16 w).mp v5).2.2 h
  have v10 : p.H 5 16 := Classical.byContradiction (fun h => s121 w v3 v7 h)
  have v11 : ¬p.H 6 16 := fun h => ((H5_16 w).mp v10).2.1 h
  have v12 : ¬p.H 5 15 := fun h => ((H5_16 w).mp v10).2.2.1 h
  have v13 : p.E 7 17 := Classical.byContradiction (fun h => s117 w v7 h v11)
  have v14 : ¬p.T 7 10 := fun h => ((T7_10 w).mp h).2.2 v13
  have v15 : p.T 6 9 := Classical.byContradiction (fun h => s127 w v6 v14 h)
  have v16 : ¬p.T 6 8 := fun h => ((T6_9 w).mp v15).2.1 h
  have v17 : ¬p.T 5 9 := fun h => ((T5_9 w).mp h).1 v15
  have v18 : p.E 5 15 := Classical.byContradiction (fun h => a1 ((T5_10 w).mpr ⟨v6, v17, h⟩))
  have v19 : ¬p.H 5 14 := fun h => ((E5_15 w).mp v18).2.2 h
  have v20 : ¬p.D 5 14 := fun h => s147 w h v12 v9 v8
  have v21 : p.D 5 13 := Classical.byContradiction (fun h => s120 w v20 h v19)
  have v22 : ¬p.H 5 13 := fun h => ((D5_13 w).mp v21).2.2 h
  have v23 : p.H 6 14 := Classical.byContradiction (fun h => s119 w v19 h v22)
  have v24 : ¬p.D 7 14 := fun h => ((H6_14 w).mp v23).1 h
  have v25 : ¬p.H 7 14 := fun h => ((H6_14 w).mp v23).2.1 h
  have v26 : ¬p.E 6 14 := fun h => ((H6_14 w).mp v23).2.2.2 h
  have v27 : p.E 6 13 := Classical.byContradiction (fun h => s146 w v23 h)
  have v28 : p.D 7 13 := Classical.byContradiction (fun h => s110 w v24 h v25)
  have v29 : ¬p.T 6 7 := fun h => ((T6_7 w).mp h).2.2 v27
  have v30 : ¬p.H 7 13 := fun h => ((D7_13 w).mp v28).2.2 h
  have v31 : p.T 7 8 := Classical.byContradiction (fun h => v16 ((T6_8 w).mpr ⟨h, v29, v26⟩))
  have v32 : p.H 8 14 := Classical.byContradiction (fun h => s109 w v25 h v30)
  have v33 : ¬p.E 7 15 := fun h => ((T7_8 w).mp v31).2.2 h
  have v34 : ¬p.E 8 15 := fun h => ((E8_15 w).mp h).2.2 v32
  s111 w v33 v34 v25

private theorem s150 (w : Blocked p) : p.H 6 14 → p.T 6 11 → False :=
  fun a0 a1 =>
  have v0 : ¬p.E 6 17 := fun h => ((T6_11 w).mp a1).2.2 h
  have v1 : ¬p.T 6 10 := fun h => ((T6_11 w).mp a1).2.1 h
  have v2 : ¬p.D 7 14 := fun h => ((H6_14 w).mp a0).1 h
  have v3 : ¬p.H 7 14 := fun h => ((H6_14 w).mp a0).2.1 h
  have v4 : ¬p.E 6 14 := fun h => ((H6_14 w).mp a0).2.2.2 h
  have v5 : p.E 6 13 := Classical.byContradiction (fun h => s146 w a0 h)
  have v6 : p.D 7 13 := Classical.byContradiction (fun h => s110 w v2 h v3)
  have v7 : ¬p.T 6 7 := fun h => ((T6_7 w).mp h).2.2 v5
  have v8 : ¬p.H 7 13 := fun h => ((D7_13 w).mp v6).2.2 h
  have v9 : p.H 8 14 := Classical.byContradiction (fun h => s109 w v3 h v8)
  have v10 : ¬p.E 8 15 := fun h => ((E8_15 w).mp h).2.2 v9
  have v11 : p.E 7 15 := Classical.byContradiction (fun h => s111 w h v10 v3)
  have v12 : ¬p.T 7 8 := fun h => ((T7_8 w).mp h).2.2 v11
  have v13 : p.T 6 8 := Classical.byContradiction (fun h => h ((T6_8 w).mpr ⟨v12, v7, v4⟩))
  have v14 : ¬p.T 6 9 := fun h => ((T6_9 w).mp h).2.1 v13
  have v15 : p.T 7 10 := Classical.byContradiction (fun h => s127 w v1 h v14)
  have v16 : ¬p.T 7 9 := fun h => ((T7_10 w).mp v15).2.1 h
  have v17 : ¬p.E 7 17 := fun h => ((T7_10 w).mp v15).2.2 h
  have v18 : p.T 8 9 := Classical.byContradiction (fun h => s126 w v16 h v12)
  have v19 : p.H 6 16 := Classical.byContradiction (fun h => s117 w v0 v17 h)
  have v20 : ¬p.E 8 17 := fun h => ((T8_9 w).mp v18).2.2 h
  have v21 : ¬p.H 7 16 := fun h => ((H6_16 w).mp v19).2.1 h
  s112 w v17 v20 v21

private theorem s151 (w : Blocked p) : p.D 5 14 → ¬p.H 4 15 → ¬p.E 4 15 → ¬p.E 4 14 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : ¬p.H 4 14 := fun h => ((H4_14 w).mp h).1 a0
  have v1 : p.H 5 15 := Classical.byContradiction (fun h => s147 w a0 h a1 a2)
  have v2 : p.E 5 15 := Classical.byContradiction (fun h => a2 ((E4_15 w).mpr ⟨h, a3, v0⟩))
  ((H5_15 w).mp v1).2.2.2 v2

private theorem s152 (w : Blocked p) : ¬p.H 5 14 → ¬p.D 5 14 → ¬p.H 6 14 → False :=
  fun a0 a1 a2 =>
  have v0 : p.H 5 13 := Classical.byContradiction (fun h => s119 w a0 a2 h)
  have v1 : p.D 5 13 := Classical.byContradiction (fun h => s120 w a1 h a0)
  ((D5_13 w).mp v1).2.2 v0

private theorem s153 (w : Blocked p) : p.T 4 10 → ¬p.T 4 11 → False :=
  fun a0 a1 =>
  have v0 : ¬p.T 4 12 := fun h => s141 w h
  have v1 : ¬p.T 5 13 := fun h => s140 w h
  have v2 : ¬p.T 5 10 := fun h => ((T4_10 w).mp a0).1 h
  have v3 : ¬p.E 4 14 := fun h => ((T4_10 w).mp a0).2.2 h
  have v4 : ¬p.T 5 12 := fun h => s148 w h v2
  have v5 : p.E 4 16 := Classical.byContradiction (fun h => v0 ((T4_12 w).mpr ⟨v4, a1, h⟩))
  have v6 : p.T 6 13 := Classical.byContradiction (fun h => s131 w v1 h v4)
  have v7 : ¬p.E 4 15 := fun h => ((E4_16 w).mp v5).2.1 h
  have v8 : ¬p.H 4 15 := fun h => ((E4_16 w).mp v5).2.2 h
  have v9 : ¬p.T 6 12 := fun h => ((T6_13 w).mp v6).2.1 h
  have v10 : ¬p.E 6 19 := fun h => ((T6_13 w).mp v6).2.2 h
  have v11 : p.E 7 19 := Classical.byContradiction (fun h => s145 w h v10)
  have v12 : ¬p.T 7 12 := fun h => ((T7_12 w).mp h).2.2 v11
  have v13 : p.T 6 11 := Classical.byContradiction (fun h => s128 w v9 v12 h)
  have v14 : ¬p.H 6 14 := fun h => s150 w h v13
  have v15 : ¬p.D 5 14 := fun h => s151 w h v8 v7 v3
  have v16 : p.H 5 14 := Classical.byContradiction (fun h => s152 w h v15 v14)
  have v17 : ¬p.E 5 15 := fun h => ((E5_15 w).mp h).2.2 v16
  have v18 : ¬p.H 4 14 := fun h => ((H4_14 w).mp h).2.1 v16
  v7 ((E4_15 w).mpr ⟨v17, v3, v18⟩)

private theorem s154 (w : Blocked p) : p.T 5 11 → False :=
  fun a0 =>
  have v0 : ¬p.T 5 13 := fun h => s140 w h
  have v1 : ¬p.T 6 11 := fun h => ((T5_11 w).mp a0).1 h
  have v2 : ¬p.T 5 12 := fun h => ((T5_12 w).mp h).2.1 a0
  have v3 : p.T 6 13 := Classical.byContradiction (fun h => s131 w v0 h v2)
  have v4 : ¬p.T 6 12 := fun h => ((T6_13 w).mp v3).2.1 h
  have v5 : ¬p.E 6 19 := fun h => ((T6_13 w).mp v3).2.2 h
  have v6 : p.T 7 12 := Classical.byContradiction (fun h => s128 w v4 h v1)
  have v7 : p.E 7 19 := Classical.byContradiction (fun h => s145 w h v5)
  ((T7_12 w).mp v6).2.2 v7

private theorem s155 (w : Blocked p) : ¬p.T 4 11 → ¬p.T 4 10 → False :=
  fun a0 a1 =>
  have v0 : ¬p.T 4 12 := fun h => s141 w h
  have v1 : ¬p.E 4 17 := fun h => s142 w h
  have v2 : ¬p.H 4 16 := fun h => s144 w h
  have v3 : ¬p.T 5 11 := fun h => s154 w h
  have v4 : p.E 4 15 := Classical.byContradiction (fun h => a0 ((T4_11 w).mpr ⟨v3, a1, h⟩))
  have v5 : ¬p.E 4 16 := fun h => ((E4_16 w).mp h).2.1 v4
  have v6 : p.E 5 17 := Classical.byContradiction (fun h => v1 ((E4_17 w).mpr ⟨h, v5, v2⟩))
  have v7 : p.T 5 12 := Classical.byContradiction (fun h => v0 ((T4_12 w).mpr ⟨h, a0, v5⟩))
  ((T5_12 w).mp v7).2.2 v6

private theorem s156 (w : Blocked p) : ¬p.T 4 11 → False :=
  fun a0 =>
  have v0 : ¬p.T 4 10 := fun h => s153 w h a0
  s155 w a0 v0

private theorem s157 (w : Blocked p) : p.E 4 15 → False :=
  fun a0 =>
  have v0 : p.T 4 11 := Classical.byContradiction (fun h => s156 w h)
  ((T4_11 w).mp v0).2.2 a0

private theorem s158 (w : Blocked p) : p.T 3 11 → False :=
  fun a0 =>
  have v0 : p.T 4 11 := Classical.byContradiction (fun h => s156 w h)
  ((T3_11 w).mp a0).1 v0

private theorem s159 (w : Blocked p) : ¬p.E 3 15 → False :=
  fun a0 =>
  have v0 : ¬p.T 3 11 := fun h => s158 w h
  have v1 : ¬p.T 3 12 := fun h => s134 w h
  have v2 : ¬p.T 4 12 := fun h => s141 w h
  v1 ((T3_12 w).mpr ⟨v2, v0, a0⟩)

private theorem s160 (w : Blocked p) : p.H 3 14 → False :=
  fun a0 =>
  have v0 : p.E 3 15 := Classical.byContradiction (fun h => s159 w h)
  ((E3_15 w).mp v0).2.2 a0

private theorem s161 (w : Blocked p) : ¬p.H 4 14 → ¬p.E 5 15 → False :=
  fun a0 a1 =>
  have v0 : ¬p.H 3 14 := fun h => s160 w h
  have v1 : ¬p.E 4 15 := fun h => s157 w h
  have v2 : p.E 4 14 := Classical.byContradiction (fun h => v1 ((E4_15 w).mpr ⟨a1, h, a0⟩))
  have v3 : p.H 3 13 := Classical.byContradiction (fun h => s124 w v0 a0 h)
  have v4 : ¬p.E 4 13 := fun h => ((E4_14 w).mp v2).2.1 h
  have v5 : ¬p.H 3 12 := fun h => ((H3_13 w).mp v3).2.2.1 h
  have v6 : ¬p.E 3 13 := fun h => ((H3_13 w).mp v3).2.2.2 h
  s123 w v6 v4 v5

private theorem s162 (w : Blocked p) : p.H 5 14 → False :=
  fun a0 =>
  have v0 : ¬p.E 5 15 := fun h => ((E5_15 w).mp h).2.2 a0
  have v1 : ¬p.H 4 14 := fun h => ((H4_14 w).mp h).2.1 a0
  s161 w v1 v0

private theorem s163 (w : Blocked p) : ¬p.H 6 14 → False :=
  fun a0 =>
  have v0 : ¬p.H 5 14 := fun h => s162 w h
  have v1 : ¬p.H 3 14 := fun h => s160 w h
  have v2 : p.H 5 13 := Classical.byContradiction (fun h => s119 w v0 a0 h)
  have v3 : p.D 5 14 := Classical.byContradiction (fun h => s152 w v0 h a0)
  have v4 : ¬p.D 5 13 := fun h => ((D5_13 w).mp h).2.2 v2
  have v5 : ¬p.H 4 13 := fun h => ((H4_13 w).mp h).2.1 v2
  have v6 : ¬p.H 4 14 := fun h => ((H4_14 w).mp h).1 v3
  have v7 : p.D 4 13 := Classical.byContradiction (fun h => s122 w h v4 v5)
  have v8 : p.H 3 13 := Classical.byContradiction (fun h => s124 w v1 v6 h)
  ((H3_13 w).mp v8).1 v7

private theorem s164 (w : Blocked p) : p.D 7 14 → False :=
  fun a0 =>
  have v0 : p.H 6 14 := Classical.byContradiction (fun h => s163 w h)
  ((H6_14 w).mp v0).1 a0

private theorem s165 (w : Blocked p) : p.H 7 14 → False :=
  fun a0 =>
  have v0 : p.H 6 14 := Classical.byContradiction (fun h => s163 w h)
  ((H6_14 w).mp v0).2.1 a0

private theorem s167 (w : Blocked p) : p.E 6 14 → False :=
  fun a0 =>
  have v0 : p.H 6 14 := Classical.byContradiction (fun h => s163 w h)
  ((H6_14 w).mp v0).2.2.2 a0

private theorem s168 (w : Blocked p) : ¬p.E 6 13 → False :=
  fun a0 =>
  have v0 : p.H 6 14 := Classical.byContradiction (fun h => s163 w h)
  s146 w v0 a0

private theorem s169 (w : Blocked p) : p.T 6 11 → False :=
  fun a0 =>
  have v0 : p.H 6 14 := Classical.byContradiction (fun h => s163 w h)
  s150 w v0 a0

private theorem s170 (w : Blocked p) : ¬p.D 7 13 → False :=
  fun a0 =>
  have v0 : ¬p.H 7 14 := fun h => s165 w h
  have v1 : ¬p.D 7 14 := fun h => s164 w h
  s110 w v1 a0 v0

private theorem s171 (w : Blocked p) : p.T 6 7 → False :=
  fun a0 =>
  have v0 : p.E 6 13 := Classical.byContradiction (fun h => s168 w h)
  ((T6_7 w).mp a0).2.2 v0

private theorem s172 (w : Blocked p) : ¬p.T 5 10 → False :=
  fun a0 =>
  have v0 : ¬p.T 6 11 := fun h => s169 w h
  have v1 : ¬p.T 5 11 := fun h => s154 w h
  s130 w v1 v0 a0

private theorem s173 (w : Blocked p) : p.H 7 13 → False :=
  fun a0 =>
  have v0 : p.D 7 13 := Classical.byContradiction (fun h => s170 w h)
  ((D7_13 w).mp v0).2.2 a0

private theorem s174 (w : Blocked p) : p.T 5 9 → False :=
  fun a0 =>
  have v0 : p.T 5 10 := Classical.byContradiction (fun h => s172 w h)
  ((T5_10 w).mp v0).2.1 a0

private theorem s176 (w : Blocked p) : ¬p.H 8 14 → False :=
  fun a0 =>
  have v0 : ¬p.H 7 13 := fun h => s173 w h
  have v1 : ¬p.H 7 14 := fun h => s165 w h
  s109 w v1 a0 v0

private theorem s177 (w : Blocked p) : p.E 8 15 → False :=
  fun a0 =>
  have v0 : p.H 8 14 := Classical.byContradiction (fun h => s176 w h)
  ((E8_15 w).mp a0).2.2 v0

private theorem s178 (w : Blocked p) : ¬p.E 7 15 → False :=
  fun a0 =>
  have v0 : ¬p.E 8 15 := fun h => s177 w h
  have v1 : ¬p.H 7 14 := fun h => s165 w h
  s111 w a0 v0 v1

private theorem s179 (w : Blocked p) : p.T 7 8 → False :=
  fun a0 =>
  have v0 : p.E 7 15 := Classical.byContradiction (fun h => s178 w h)
  ((T7_8 w).mp a0).2.2 v0

private theorem s180 (w : Blocked p) : ¬p.T 6 8 → False :=
  fun a0 =>
  have v0 : ¬p.T 7 8 := fun h => s179 w h
  have v1 : ¬p.E 6 14 := fun h => s167 w h
  have v2 : ¬p.T 6 7 := fun h => s171 w h
  a0 ((T6_8 w).mpr ⟨v0, v2, v1⟩)

private theorem s181 (w : Blocked p) : p.T 6 9 → False :=
  fun a0 =>
  have v0 : p.T 6 8 := Classical.byContradiction (fun h => s180 w h)
  ((T6_9 w).mp a0).2.1 v0

private theorem s182 (w : Blocked p) : p.T 5 8 → False :=
  fun a0 =>
  have v0 : p.T 6 8 := Classical.byContradiction (fun h => s180 w h)
  ((T5_8 w).mp a0).1 v0

private theorem s183 (w : Blocked p) : False :=
  have v0 : ¬p.T 5 8 := fun h => s182 w h
  have v1 : ¬p.T 6 9 := fun h => s181 w h
  have v2 : ¬p.T 5 9 := fun h => s174 w h
  s129 w v2 v1 v0

/-- A one at site six forces a one at site seven. -/
theorem force (h : Laws p) (x : p.T 2 12) : p.T 2 14 :=
  Classical.byContradiction fun gap => s183 ⟨h, x, gap⟩

#print axioms force
end BCert.Row12.LeftCertificate.High
