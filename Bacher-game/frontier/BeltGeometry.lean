import PackStencil

/-! In row k = 3q+1, the suffix splits at site 2q+1. The same
coordinate tests work on both sides, including their endpoints.
The variable t counts backward from quotient 2q+1.
-/
namespace BCert.Late
open Counterflow Advance
variable {q r h a t z d c : Nat}

structure Belt (q r h : Nat) : Prop where
  big : 12 ≤ q
  band : (h=1 ∧ q+3 ≤ r ∧ r ≤ 2*q+1) ∨ (h=2 ∧ 2*q+2 ≤ r ∧ r ≤ 3*q)

def point (q r t z : Nat) := (2*q+1-t)*(6*q+2)+2*r+z-24
def mult (q t d : Nat) := 2*q-t+d

/-- Each test specifies a slope and the value at q = 12. -/
def below (h a t z d c : Nat) : Bool :=
  decide (a≤6 ∧ t≤5 ∧ 6*d ≤ 6+2*h+2*a ∧
    24+c+74*d+a*t+2*h ≤ 74+2*(12*h+4)+z+a*(24+d))

def above (h a t z d : Nat) : Bool :=
  decide (a≤6 ∧ t≤5 ∧ 6+2*(h+1)+2*a ≤ 6*d ∧
    74+2*(12*(h+1)+2)+z+a*(24+d) < 24+74*d+a*t+2*h)

theorem scale (p : Belt q r h) (ha : a≤6) (ht : t≤5) :
    point q r t z + 24 + d*(6*q+2) + a*t =
      (6*q+2-a)*mult q t d + (6*q+2)+2*r+z+a*(2*q+d) := by
  have b := p.big
  have hr : 12 ≤ r := by have := p.band;omega
  have x : (2*q+1-t)*(6*q+2) + d*(6*q+2) =
      (6*q+2-a)*mult q t d + a*mult q t d + (6*q+2) := by
    rw [← Nat.add_mul,← Nat.add_mul, Nat.sub_add_cancel (by omega : a≤6*q+2),
      Nat.mul_comm (6*q+2),← Nat.succ_mul]
    congr 1
    unfold mult
    omega
  have e : a*mult q t d+a*t=a*(2*q+d) := by
    rw [← Nat.mul_add,show mult q t d+t=2*q+d by unfold mult;omega]
  unfold point
  omega

theorem lower (p : Belt q r h) (ok : below h a t z d c = true) :
    (6*q+2-a)*mult q t d + c ≤ point q r t z := by
  obtain ⟨ha,ht,slope,base⟩ := of_decide_eq_true ok
  have b := p.big
  have low : h*q+4 ≤ r+h := by rcases p.band with ⟨rfl,l,_⟩|⟨rfl,l,_⟩ <;> omega
  have e := scale (z:=z) (d:=d) p ha ht
  have adj := Nat.mul_le_mul_right (q-12) slope
  have ax (x : Nat) : x*q = x*(q-12)+x*12 := by
    rw [← Nat.mul_add,Nat.sub_add_cancel b]
  rw [Nat.mul_add d,Nat.mul_add a, Nat.mul_left_comm d 6 q, Nat.mul_left_comm a 2 q] at e
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 h, Nat.mul_assoc 2 a, Nat.mul_assoc 6 d] at adj
  have A := ax a
  have H := ax h
  have D := ax d
  rw [Nat.mul_comm a 12] at A
  rw [Nat.mul_comm h 12] at H
  rw [Nat.mul_add a] at base
  omega

theorem upper (p : Belt q r h) (ok : above h a t z d = true) :
    point q r t z < (6*q+2-a)*mult q t d := by
  obtain ⟨ha,ht,slope,base⟩ := of_decide_eq_true ok
  have b := p.big
  have high : r+h ≤ (h+1)*q+2 := by
    rcases p.band with ⟨rfl,_,u⟩|⟨rfl,_,u⟩ <;> omega
  have e := scale (z:=z) (d:=d) p ha ht
  have adj := Nat.mul_le_mul_right (q-12) slope
  have ax (x : Nat) : x*q = x*(q-12)+x*12 := by
    rw [← Nat.mul_add,Nat.sub_add_cancel b]
  rw [Nat.mul_add d,Nat.mul_add a, Nat.mul_left_comm d 6 q, Nat.mul_left_comm a 2 q] at e
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 (h+1), Nat.mul_assoc 2 a, Nat.mul_assoc 6 d] at adj
  have A := ax a
  have H := ax (h+1)
  have D := ax d
  rw [Nat.mul_comm a 12] at A
  rw [Nat.mul_comm (h+1) 12] at H
  rw [Nat.mul_add a] at base
  omega

def checked (h a t z d : Nat) := below h a t z d 0 && above h a t z (d+1)
def opening (h a : Nat) := 1+(h+a)/3
def gateAt (h a t z c : Nat) :=
  checked h a t z (opening h a) && (t+opening h a)%2==c

theorem exactQuot (p : Belt q r h) (ok : checked h a t z d = true) :
    point q r t z / (6*q+2-a) = mult q t d := by
  obtain ⟨l,u⟩ := (Bool.and_eq_true _ _).mp ok
  have a1 := lower p l
  have a2 := upper p u
  rw [Nat.mul_comm] at a1 a2
  exact Nat.div_eq_of_lt_le a1 a2

theorem exactGate (p : Belt q r h) (ok : gateAt h a t z c = true) :
    (point q r t z / (6*q+2-a))%2=c := by
  obtain ⟨l,u⟩ := (Bool.and_eq_true _ _).mp ok
  have ht := (of_decide_eq_true ((Bool.and_eq_true _ _).mp l).1).2.1
  rw [beq_iff_eq] at u
  rw [exactQuot p l,mult]
  have b := p.big
  omega

theorem room (p : Belt q r h) (ht : t≤5) :
    2*(6*q+2-a) < point q r t z := by
  have b := p.big
  have l := Nat.mul_le_mul_right (6*q+2) (by omega : 3≤2*q+1-t)
  unfold point
  omega

theorem previous (p : Belt q r h) (hz : 1≤z) :
    point q r t z - 1 = point q r t (z-1) := by
  have b := p.big
  have hr := p.band
  unfold point
  omega

theorem older (p : Belt q r h) (ha : a≤6) (ht : t≤5) :
    point q r t z - (6*q+2-a) = point q r (t+1) (z+a) := by
  have b := p.big
  have hr := p.band
  have n : (2*q+1-t)*(6*q+2) = (2*q+1-(t+1))*(6*q+2)+(6*q+2) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one,show 2*q+1-(t+1)+1=2*q+1-t by omega]
  unfold point
  omega

theorem evenness (p : Belt q r h) : point q r t z %2=z%2 := by
  have b := p.big
  have hr := p.band
  have e : (2*q+1-t)*(6*q+2)%2=0 := by
    rw [Nat.mul_mod,show (6*q+2)%2=0 by omega,Nat.mul_zero]
  unfold point
  omega

#print axioms lower
#print axioms upper
#print axioms exactQuot
#print axioms exactGate
#print axioms older

end BCert.Late
