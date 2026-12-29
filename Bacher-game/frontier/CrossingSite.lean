import PackStencil

/-! The observation time here can be chosen separately from the row
index. For a fixed site, use three small windows in paired coordinates.
The first two physical rows have the opposite gates to the next three. -/
namespace BCert.CrossingTime
open Counterflow Advance
variable {k j r a t z : Nat}

structure Band (k j r : Nat) : Prop where
  late : 12 ≤ j
  fit : 3*j ≤ k
  left : k+4 ≤ r+2*j
  right : r+j+7 ≤ k

def col (k j r t z : Nat) := 2*k*(2*j+1-t)+2*r+z-24
def sector (j a t : Nat) := 2*j+1-t+(if a < 2 then 0 else 1)
def gate (a t : Nat) := (1+t+(if a<2 then 0 else 1))%2
def small (t z : Nat) := decide (1 ≤ t ∧ t ≤ 3 ∧ 18 ≤ z ∧ z ≤ 28)
def near (a t z : Nat) := decide (a ≤ 4) && small t z

theorem level (p : Band k j r) (ha : a≤4) (loc : small t z=true) :
    col k j r t z / (2*k-a) = sector j a t := by
  obtain ⟨l,f,b,h⟩ := p
  obtain ⟨t1,t2,y1,y2⟩ := of_decide_eq_true loc
  have exp : col k j r t z + 24 =
      (2*k-a)*(2*j+1-t)+2*r+z+a*(2*j+1-t) := by
    unfold col
    have ha0 := Nat.mul_le_mul_right (2*j+1-t) (show a≤2*k by omega)
    rw [Nat.sub_mul, Nat.sub_add_cancel (by omega : 24 ≤ 2*k*(2*j+1-t)+2*r+z)]
    rw [show 2*k*(2*j+1-t) = (2*k*(2*j+1-t) - a*(2*j+1-t))+a*(2*j+1-t) from
      (Nat.sub_add_cancel ha0).symm]
    rw [Nat.add_sub_cancel]
    omega
  have bounds :
      (2*k-a)*sector j a t ≤ col k j r t z ∧
      col k j r t z < (2*k-a)*(sector j a t+1) := by
    unfold sector
    rw [Nat.mul_add (2*k-a) _ 1, Nat.mul_one,Nat.mul_add (2*k-a) (2*j+1-t)]
    split
    · rename_i low
      have c := Nat.mul_le_mul_right (2*j+1-t) (show a≤1 by omega)
      rw [Nat.mul_zero]
      omega
    · rename_i high
      have c := Nat.mul_le_mul_right (2*j+1-t) (show 2≤a by omega)
      have d := Nat.mul_le_mul_right (2*j+1-t) ha
      rw [Nat.mul_one]
      omega
  exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm];exact bounds.1)
    (by rw [Nat.mul_comm];exact bounds.2)

theorem opened (p : Band k j r) (ha : a≤4) (loc : small t z=true) :
    col k j r t z / (2*k-a) % 2 = gate a t := by
  rw [level p ha loc, gate, sector]
  have l := p.late
  have tt := (of_decide_eq_true loc).2.1
  split <;> omega

theorem room (p : Band k j r) (loc : small t z=true) :
    2*(2*k-a)< col k j r t z := by
  obtain ⟨l,f,b,h⟩ := p
  obtain ⟨t1,t2,y1,y2⟩ := of_decide_eq_true loc
  have u := Nat.mul_le_mul_left (2*k) (show 3 ≤ 2*j+1-t by omega)
  unfold col
  omega

theorem west (p : Band k j r) (loc : small t z=true) :
    col k j r t z - 1 = col k j r t (z-1) := by
  obtain ⟨l,f,b,h⟩ := p
  obtain ⟨t1,t2,y1,y2⟩ := of_decide_eq_true loc
  unfold col
  omega

theorem lag (p : Band k j r) (ha : a≤4) (loc : small t z=true) :
    col k j r t z - (2*k-a) = col k j r (t+1) (z+a) := by
  obtain ⟨l,f,b,h⟩ := p
  obtain ⟨t1,t2,y1,y2⟩ := of_decide_eq_true loc
  have e : 2*k*(2*j+1-t) = 2*k*(2*j+1-(t+1))+2*k := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one, show 2*j+1-(t+1)+1=2*j+1-t by omega]
  unfold col
  omega

theorem parity (p : Band k j r) :
    col k j r t z % 2 = z%2 := by
  obtain ⟨l,f,b,h⟩ := p
  have e : 2*k*(2*j+1-t)%2=0 := by rw [Nat.mul_mod,show 2*k%2=0 by omega];simp
  unfold col
  omega

def tile (L : Field) (k j r : Nat) : Surface where
  E a t z := L.E (2*k-a) (col k j r t z)
  D a t z := L.D (2*k-a) (col k j r t z)
  H a t z := L.H (2*k-a) (col k j r t z)

#print axioms level
#print axioms opened
#print axioms lag
end BCert.CrossingTime
