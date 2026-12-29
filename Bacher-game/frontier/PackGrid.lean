/-!
A rectangle of earlier positions on the interior of the last
update. The signed column offset is z minus 24. The actual range
varies with row and time, as recorded by the two tests in site.
-/
namespace BCert.Counterflow

def col (b i s t z : Nat) := (b-1-t)*i + 2*s + z - 24
def quo (b a t : Nat) := b-1-t+a/3

structure Interior (b i s : Nat) : Prop where
  large : 72 ≤ b
  even : b%2 = 0
  size : i = 3*b-2 ∨ i = 3*b-4
  lo : 18 ≤ s
  hi : 2*s+2*b+36 ≤ i

def site (a t z : Nat) : Bool :=
  decide (a ≤ 24 ∧ t ≤ 18 ∧ 1 ≤ z ∧
    24+a*(t+1) < 36+z+(a%3)*72+(a/3)*(a+2) ∧
    z+(a/3)*(a+4)+a < 60+a*(t+1)+(2-a%3)*72)

variable {a b i s t z : Nat}

theorem balance (p : Interior b i s) (ha : a ≤ 24) (ht : t ≤ 18) :
    (i-a)*quo b a t + (a%3)*b + (a/3)*(a+(3*b-i)) =
    (b-1-t)*i + a*(t+1) := by
  have big := p.large
  have form := p.size
  have e : (i-a)*quo b a t + a*quo b a t = i*quo b a t := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : a ≤ i)]
  have f : a*quo b a t + a*(t+1) = a*b+(a/3)*a := by
    rw [← Nat.mul_add, Nat.mul_comm (a/3), ←Nat.mul_add,
      show quo b a t + (t+1) = b + a/3 by unfold quo; omega]
  have g : i*quo b a t = (b-1-t)*i+(a/3)*i := by
    rw [Nat.mul_comm,quo,Nat.add_mul]
  have u : a*b = (a%3)*b+(a/3)*(3*b) := by
    rw [← Nat.mul_assoc, ← Nat.add_mul,show a%3+a/3*3=a by omega]
  have w : (a/3)*(3*b) = (a/3)*i+(a/3)*(3*b-i) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : i ≤ 3*b)]
  rw [Nat.mul_add (a/3) a]
  omega

theorem bounds (p : Interior b i s) (h : site a t z = true) :
    (i-a)*quo b a t < col b i s t z ∧
    col b i s t z < (i-a)*(quo b a t+1) := by
  obtain ⟨ha,ht,_,l,u⟩ := of_decide_eq_true h
  have big := p.large
  have size := p.size
  have lo := p.lo
  have hi := p.hi
  have eq := balance p ha ht
  have lb := Nat.mul_le_mul_left (a%3) big
  have ub := Nat.mul_le_mul_left (2-a%3) big
  have q : (2-a%3)*b + (a%3)*b = 2*b := by
    rw [←Nat.add_mul, Nat.sub_add_cancel (by omega : a%3 ≤ 2)]
  have d := Nat.mul_le_mul_left (a/3) (show a+2 ≤ a+(3*b-i) by omega)
  have e := Nat.mul_le_mul_left (a/3) (show a+(3*b-i) ≤ a+4 by omega)
  rw [Nat.mul_add (i-a),Nat.mul_one]
  unfold col
  omega

theorem quotient (p : Interior b i s) (h : site a t z = true) :
    col b i s t z / (i-a) = quo b a t := by
  have ⟨x,y⟩ := bounds p h
  rw [Nat.mul_comm] at x y
  exact Nat.div_eq_of_lt_le (Nat.le_of_lt x) y

theorem height (p : Interior b i s) (h : site a t z = true) :
    2*(i-a) < col b i s t z := by
  have big := p.large
  have ht := (of_decide_eq_true h).2.1
  have lb := Nat.mul_le_mul_left (i-a) (show 2 ≤ quo b a t by unfold quo;omega)
  have x := (bounds p h).1
  omega

theorem west (p : Interior b i s) (hz : 1 ≤ z) :
    col b i s t z - 1 = col b i s t (z-1) := by
  have lo := p.lo
  unfold col
  omega

theorem lag (p : Interior b i s) (ha : a ≤ 24) (ht : t ≤ 18) :
    col b i s t z - (i-a) = col b i s (t+1) (z+a) := by
  have big := p.large
  have size := p.size
  have lo := p.lo
  have h : (b-1-t)*i=(b-1-(t+1))*i+i := by
    rw [←Nat.succ_mul, Nat.succ_eq_add_one,show b-1-(t+1)+1=b-1-t by omega]
  unfold col
  omega

theorem parity (p : Interior b i s) : col b i s t z % 2 = z%2 := by
  have lo := p.lo
  have ev := p.even
  have size := p.size
  have h : (b-1-t)*i%2=0 := by
    rw [Nat.mul_mod,show i%2=0 by omega,Nat.mul_zero]
  unfold col
  omega

end BCert.Counterflow
open BCert.Counterflow
#print axioms balance
#print axioms bounds
#print axioms quotient
#print axioms height
#print axioms west
#print axioms lag
#print axioms parity
