import SeedList

namespace BCert.RaySeed
open RaySymbolic RayGap
variable {L : Set BCert.Pos} {S : Set ℕ} {k b r x y d l : ℕ}

private theorem odd_index (hk : 0<k) (er : r%2=0) (ox : x%2=1) :
    ∃ j<2*k, x ≡ r+(2*j+1) [MOD 4*k] := by
  let t := x+4*k*r-r
  have pos : r≤4*k*r := Nat.le_mul_of_pos_left r (by omega)
  have e : r+t=x+4*k*r := by unfold t;omega
  have par : t%2=1 := by
    rw [Nat.mul_assoc] at e
    omega
  have h : (t%(4*k))%2=1 := by
    rw [Nat.mod_mod_of_dvd t (show 2∣4*k from ⟨2*k,by omega⟩),par]
  let j := t%(4*k)/2
  have rem : t%(4*k)=2*j+1 := by unfold j;omega
  have bound := Nat.mod_lt t (by omega : 0<4*k)
  refine ⟨j,by omega,?_⟩
  unfold Nat.ModEq
  rw [←rem,Nat.add_mod_mod,e,Nat.add_mul_mod_self_left]

private theorem ray_data (hk : 0<k) (hb : b%(4*k)=1) :
    b%(2*k)=1 ∧ (b/(2*k))%2=0 := by
  have h := Nat.mod_add_div b (4*k)
  rw [hb,show 4*k*(b/(4*k))=2*k*(2*(b/(4*k))) by ring] at h
  have e : b%(2*k)=1 := by
    calc
      b%(2*k) = (1+2*k*(2*(b/(4*k))))%(2*k) := congrArg (· % (2*k)) h.symm
      _ = 1 := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 1<2*k)]
  refine ⟨e,?_⟩
  have e' := Nat.mod_add_div b (2*k)
  rw [e] at e'
  have f := Nat.eq_of_mul_eq_mul_left (by omega : 0<2*k)
    (show 2*k*(b/(2*k))=2*k*(2*(b/(4*k))) by omega)
  rw [f]
  omega

theorem odd_site (law : BCert.IsPSet L) (sg : Segment k l (column L k b r))
    (hb : b%(4*k)=1) (er : r%2=0) (ox : x%2=1) (bx : bound (2*k) b≤x)
    (yes : triple L (2*k) b x) :
    ∃ i<k-1, x ≡ r+(2*k+1)+2*i [MOD 4*k] := by
  have lk := sg.1
  have hk : 0<k := by omega
  obtain ⟨j,hj,ej⟩ := odd_index hk er ox
  have bu : b ≡ 1 [MOD 4*k] := by
    unfold Nat.ModEq
    rw [hb,Nat.mod_eq_of_lt (by omega : 1<4*k)]
  have e : r+(2*j+1)*b ≡ x [MOD 4*k] := by
    have p := (bu.mul_left (2*j+1)).add_left r
    rw [Nat.mul_one] at p
    exact p.trans ej.symm
  have occ : column L k b r (2*j+1) :=
    (sample_eq law hk (ray_data hk hb).1 bx e).mpr yes
  have jk : k≤j := le_of_not_gt (fun h => (sg.2 j h).2.1 occ)
  obtain ⟨i,rfl⟩ : ∃ i, j=k+i := ⟨j-k,by omega⟩
  have il := ((sg.2 i (by omega)).2.2.2).mp occ
  exact ⟨i,by omega,by rwa [show r+(2*k+1)+2*i=r+(2*(k+i)+1) by omega]⟩

/-- For a=2k in {2,4,6,8,14}, fix one normalized witness b=1 mod 2a.
    Every sufficiently large odd normalized member then lies in a single
    arc of at most k−1 consecutive odd residues. For k=1 this arc is empty. -/
theorem odd_arc (good : Good S) (hd : 0<d) (ha : d*(2*k)∈S) (hm : d*b∈S)
    (listed : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=7) (hb : b%(4*k)=1) :
    ∃ c, c%2=1 ∧ ∀ x≥bound (2*k) b, d*x∈S → x%2=1 →
      ∃ i<k-1, x ≡ c+2*i [MOD 4*k] := by
  have hk : 0<k := by omega
  have same := ray_data hk hb
  obtain ⟨L,law⟩ := BCert.exists_game
  obtain ⟨r,l,hr,sg⟩ := all_rows law listed same.1
  have er := hr.trans same.2
  have pb : 0<b := Nat.pos_of_ne_zero (by intro h;subst b;simp at hb)
  have ne : 2*k≠b := by
    intro e
    have h := same.1
    rw [←e,Nat.mod_self] at h
    contradiction
  have big : 2*k+b<bound (2*k) b := by
    unfold bound
    have := Nat.le_mul_of_pos_left (3*(2*k)+b) pb
    omega
  refine ⟨r+(2*k+1),by omega,fun x bx hx ox => odd_site law sg hb er ox bx ?_⟩
  exact member (S:={z | d*z∈S}) law (pull good hd) ha hm hx ne (by omega)

/-- In particular the odd classes at differences a−2 and a+2 cannot
    persist together. Subtracting a alone only excludes a difference of a. -/
theorem across (good : Good S) (hd : 0<d) (ha : d*(2*k)∈S) (hm : d*b∈S)
    (listed : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=7) (hb : b%(4*k)=1)
    (hx : d*x∈S) (hy : d*y∈S) (ox : x%2=1) (oy : y%2=1)
    (bx : bound (2*k) b≤x) (by' : bound (2*k) b≤y)
    {g : ℕ} (lo : 2*k-2≤g) (hi : g≤2*k+2) : (x+g)%(4*k) ≠ y%(4*k) := by
  obtain ⟨c,_,arc⟩ := odd_arc good hd ha hm listed hb
  obtain ⟨i,bi,xi⟩ := arc x bx hx ox
  obtain ⟨j,bj,yj⟩ := arc y by' hy oy
  intro eg
  have h : x+g ≡ y [MOD 4*k] := eg
  have eq := ((xi.symm.add_right g).trans h).trans yj
  rw [Nat.add_assoc] at eq
  have e := Nat.ModEq.add_left_cancel' c eq
  unfold Nat.ModEq at e
  rw [Nat.mod_eq_of_lt (by omega : 2*i+g<4*k),Nat.mod_eq_of_lt (by omega : 2*j<4*k)] at e
  omega

#print axioms odd_arc
#print axioms across
end BCert.RaySeed
