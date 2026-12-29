import LeftSixLine

/-!
Only marked coordinates 3*r=t*n+c with 13≤c≤N+10 in four
specified rows are needed. The protection factor d*(c+3)-3*g
is strictly positive even for g=6.
-/
namespace BCert.Row12.Neighbors.Six
open Progression UnitRows PairWindow Falling
variable {L : Set Pos} {x N d f c r t n y : ℕ}

private theorem mark (rel : 3*r=t*n+c) (small : c≥13) (big : 4<n)
    (div : 2*c ∣ n+1) (fit : r<n) : evenMark n r := by
  obtain ⟨m,hm⟩ := div
  have pc : 2*m*c=n+1 := by rw [hm];ring
  have pos : 0 < 2*m := by
    by_contra no
    rw [show 2*m=0 by omega,Nat.zero_mul] at pc
    omega
  have short := Nat.mul_le_mul_left (2*m) small
  have det : 6*m*r ≡ 1 [MOD n] := by
    rw [show 6*m*r=2*m*(3*r) by ring,rel,Nat.mul_add,pc,
      show 2*m*(t*n)+(n+1)=n*(2*m*t+1)+1 by ring]
    exact Nat.ModEq.modulus_mul_add
  have unit : (6*m*r).Coprime n := det.gcd_eq.trans (Nat.coprime_one_left _)
  exact ⟨by omega,fit,Nat.Coprime.of_dvd_left (dvd_mul_left _ _) unit,
    6*m,by omega,by omega,by omega,det⟩

theorem Center.div (cx : Center L x N) (lab : label d f)
    (pos : 0<c) (hi : c≤6*(N+13)) : 2*c ∣ ix f x+1 := by
  rw [plus lab]
  exact dvd_mul_of_dvd_right (cx.divides _ pos hi) _

theorem Center.protect (cx : Center L x N) (lab : label d f) (hd : 3≤d)
    (lo : 13≤c) (hi : c≤N+10) (rel : 3*r=t*ix f x+c)
    (e : y ≡ r [MOD ix f x]) :
    ∃ z, (∀ g b, label g b → (ix b z).Coprime (ix f x)) ∧
      ix f z ≡ y [MOD ix f x] := by
  let z := x*(y+1)+y
  have ey : ix f z ≡ y [MOD ix f x] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [plus lab,show z+1=(x+1)*(y+1) by unfold z;ring,←Nat.mul_assoc,←plus lab]
    rw [show (ix f x+1)*(y+1)=ix f x*(y+1)+(y+1) by ring]
    exact Nat.ModEq.modulus_mul_add
  have pc : 3*ix f z ≡ c [MOD ix f x] := by
    apply ((ey.trans e).mul_left 3).trans
    rw [rel,Nat.mul_comm t]
    exact Nat.ModEq.modulus_mul_add
  refine ⟨z,?_,ey⟩
  intro g b hb
  have h1 := Nat.mul_le_mul_right (c+3) hd
  have h2 := Nat.mul_le_mul_right (c+3) lab.2.1
  have h3 := hb.2.1
  have unt : (d*(c+3)-3*g).Coprime (ix f x) :=
    unit_pred (dvd_trans (dvd_mul_left _ _) (cx.div lab (by omega) (by omega)))
  have eq : 3*g*ix b z ≡ d*(c+3)-3*g [MOD ix f x] := by
    apply Nat.ModEq.add_right_cancel' (3*g)
    rw [Nat.sub_add_cancel (by omega : 3*g≤d*(c+3)),
      show 3*g*ix b z + 3*g=3*(g*(ix b z+1)) by ring,
      common hb,←common lab,show 3*(d*(ix f z+1))=d*(3*ix f z+3) by ring]
    exact (pc.add_right 3).mul_left d
  exact Nat.Coprime.of_dvd_left (dvd_mul_left _ _) (eq.gcd_eq.trans unt)

theorem Center.force (law : IsPSet L) (cx : Center L x N) (lab : label d f)
    (hd : 3≤d) (dry : ¬Hit L d f x) (r t c : ℕ) (lo : 13≤c)
    (hi : c≤N+10) (rel : 3*r=t*ix f x+c) (fit : r < ix f x) :
    Probe L 1 (d*ix f x) (d*r) ↔ r%2=0 := by
  have div := cx.div lab (by omega : 0<c) (by omega)
  have h := Nat.mul_le_mul_right x lab.pos
  have hiX := cx.big
  have big : 4 < ix f x := by unfold ix;omega
  have odd : ix f x%2=1 := by
    have dv : 2 ∣ ix f x+1 := dvd_trans (dvd_mul_right _ _) div
    omega
  by_contra bad
  obtain ⟨y,py,oy,e,h1,h2⟩ := mismatch law lab.1 odd (mark rel lo big div fit) bad
  obtain ⟨z,all,eq⟩ := cx.protect lab hd lo hi rel e
  exact dry ⟨z,y,all,eq,py,oy,h1,h2⟩

#print axioms Center.protect
#print axioms Center.force
end BCert.Row12.Neighbors.Six
