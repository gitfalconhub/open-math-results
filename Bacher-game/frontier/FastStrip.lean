import FastTile

/-!
Read one quotient pair earlier. On the terminal part of the word
the two readings agree. On the initial part any new drop comes
from a drop in a single translated interval of the preceding row.
-/
namespace BCert.Advance.Fast
open Field
variable {L : Field} {i b r : Nat}

def site (i b r : Nat) := i*(b-1)+2*r

structure Top (L : Field) (i b : Nat) : Prop where
  large : 24 ≤ i
  even : i%2=0
  low : 8≤b
  evenB : b%2=0
  lower : i+2 ≤ 3*b
  upper : 3*b ≤ i+6
  sent : ∀ j, (i-1)*(b-1) < j → j%2=0 → ¬E L (i-1) j
  north : ∀ j ≥ (i-3)*b+1, Regular L (i-2) j
  here : ∀ j ≥ (i-1)*b+1, Regular L i j

theorem Top.size (p : Top L i b) : 7*i ≤ i*(b-1) :=
  by rw [Nat.mul_comm 7]; exact Nat.mul_le_mul_left _ (by have := p.low;omega)

theorem Top.position (p : Top L i b) (r : Nat) : (site i b r)%2=0 := by
  have a : (i*(b-1))%2=0 := by rw [Nat.mul_mod,p.even];simp
  unfold site;omega

theorem Top.tile (p : Top L i b) (hr : 1≤r) (fit : 2*r<i) :
    Tile L i (site i b r) := by
  have g := p.size
  have h := p.large
  have h' := p.lower
  have h0 := p.low
  have e := p.even
  have ep := p.position r
  have lo : (i-3)*b+1 ≤ site i b r-2 := by
    have big := Nat.mul_le_mul_right b (show 3≤i by omega)
    rw [Nat.mul_sub,Nat.mul_one] at g
    unfold site;rw [Nat.sub_mul, Nat.mul_sub,Nat.mul_one];omega
  have up : site i b r<i*b := by
    unfold site
    rw [Nat.mul_sub,Nat.mul_one] at g ⊢
    omega
  have u : i*(b-1)+2 ≤ site i b r := by unfold site;omega
  have q := evenOff (p.north (site i b r-1) (by omega)) (by omega) (by omega)
  refine ⟨by omega, by omega,
    oddRange (by omega : 3 ≤ i) (by omega) p.evenB (by omega) (by omega),
    oddRange (by omega : 3 ≤ i) (by omega) p.evenB (by omega) (by omega),
    evenOn (p.north _ lo) (by omega) (by omega),⟨q.1,q.2.1⟩,
    p.sent _ ?_ (by omega),p.sent _ ?_ ep⟩ <;>
    rw [Nat.sub_mul,Nat.one_mul] <;> omega

theorem Top.final (p : Top L i b) (r : Nat) :
    E L i (i*b+2*r) ↔ ¬E L i (site i b r) := by
  have e := p.position r
  have h := p.large
  have c := p.size
  have z : i*b+2*r=site i b r+i := by
    unfold site
    rw [Nat.mul_sub,Nat.mul_one] at c ⊢
    omega
  have l : (i-1)*b+1 ≤ i*b+2*r := by
    have := p.low
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  have rule := evenOn (p.here _ l) p.even (by have := p.even;omega)
  rw [rule.1,show i*b+2*r-i=site i b r by omega]

theorem Top.old (p : Top L i b) (r : Nat) :
    site i b r-i=i*(b-2)+2*r := by
  have c := p.size
  unfold site
  rw [Nat.mul_sub,Nat.mul_one] at c ⊢
  rw [Nat.mul_sub]
  omega

theorem Top.cast (p : Top L i b) (r : Nat) :
    site i b r-2=(i-2)*(b-1)+2*(r+b-2) := by
  have c := p.size
  have e := p.large
  have h := p.low
  have n := Nat.mul_le_mul_right (b-1) (show 2≤i by omega)
  unfold site
  rw [Nat.sub_mul]
  omega

theorem Top.light (p : Top L i b) (hr : 1≤r) (fit : 2*r<i) :
    H L (i-2) (site i b r-2) ↔
      2*(r+b-2)<i-2 ∧ E L (i-2) ((i-2)*b+2*(r+b-2)) := by
  have h := p.large
  have hs := p.size
  have q := p.lower
  have q' := p.upper
  have u := p.low
  have e := p.even
  have eb := p.evenB
  have high : site i b r-2 < (i-2)*(b+1) := by
    unfold site
    rw [Nat.mul_succ,Nat.sub_mul,Nat.mul_sub,Nat.mul_one]
    omega
  have lo : (i-2)*(b-1) ≤ site i b r-2 := by rw [p.cast];omega
  have base := p.cast r
  have prod : 4*(i-2) ≤ (i-2)*b := by
    rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ (by omega)
  have eq : (i-2)*b+2*(r+b-2)=site i b r-2+(i-2) := by
    rw [Nat.mul_sub,Nat.mul_one] at base
    omega
  have gate : (site i b r-2)/(i-2)%2=1 ↔ 2*(r+b-2)<i-2 := by
    by_cases early : site i b r-2 < (i-2)*b
    · have g := oddRange (by omega : 3≤i-2) (by omega) eb lo early
      omega
    have g := q0 eb (Nat.le_of_not_gt early) high
    omega
  have a := (p.tile hr fit).lag
  have rdy : (i-3)*b+1 ≤ (i-2)*b+2*(r+b-2) := by
    rw [show i-3=i-2-1 by omega,Nat.sub_mul, Nat.one_mul]
    have n := Nat.mul_le_mul_right b (show 1≤i-2 by omega)
    omega
  have hot := p.position r
  have t := evenOn (p.north _ rdy) (by omega) (by omega)
  rw [a.2.1,gate,t.1,show (i-2)*b+2*(r+b-2)-(i-2)=site i b r-2 by omega]

#print axioms Top.tile
#print axioms Top.final
#print axioms Top.old
#print axioms Top.cast
#print axioms Top.light
end BCert.Advance.Fast
