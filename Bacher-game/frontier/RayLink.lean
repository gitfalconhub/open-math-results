import RaySymbolic
import RayExclusions

namespace BCert.RaySymbolic
open RayGap
variable {L : Set BCert.Pos} {k b r x y z n t l : ℕ}

def sample (L : Set BCert.Pos) (k b x : ℕ) : Prop :=
  triple L (2*k) b (x%(4*k)+4*k*(bound (2*k) b+1))

def column (L : Set BCert.Pos) (k b r i : ℕ) := sample L k b (r+i*b)

theorem sample_eq (law : BCert.IsPSet L) (hk : 0<k) (ray : b%(2*k)=1)
    (hn : bound (2*k) b ≤ n) (e : x ≡ n [MOD 4*k]) :
    sample L k b x ↔ triple L (2*k) b n := by
  have pb : 0<b := Nat.pos_of_ne_zero (by intro h;subst b; simp at ray)
  have p (j : ℕ) (hj : bound (2*k) b ≤ j) :
      triple L (2*k) b (j+4*k) ↔ triple L (2*k) b j := by
    rw [show 4*k=2*(2*k) by omega]
    exact EvenRay.period_sharp law (by omega) (by omega) pb (.inl ray) hj
  unfold sample
  apply same p _ hn
  · simpa only [Nat.add_mul_mod_self_left,Nat.mod_mod] using
      (show x%(4*k)=n%(4*k) from e)
  · have := Nat.le_mul_of_pos_left (bound (2*k) b+1) (by omega : 0<4*k)
    omega

private theorem eq_add {m p q : ℕ} (h : x+m*p=y+m*q) : x ≡ y [MOD m] := by
  unfold Nat.ModEq
  simpa only [Nat.add_mul_mod_self_left] using congrArg (fun a => a%m) h

private theorem prev (ray : b%(2*k)=1) (big : 2*k<b) : (b-2*k)%(2*k)=1 := by
  rw [←Nat.add_mod_right (b-2*k),Nat.sub_add_cancel big.le,ray]

private theorem rule (law : BCert.IsPSet L) (hk : 0<k) (ray : b%(2*k)=1) (big : 2*k<b)
    (ey : x ≡ y [MOD 4*k]) (ez : x ≡ z+2*k [MOD 4*k]) (et : x ≡ t+b [MOD 4*k]) :
    sample L k b x ↔ ¬sample L k (b-2*k) y ∧ ¬sample L k b z ∧ ¬sample L k b t := by
  let N := bound (2*k) b+bound (2*k) (b-2*k)+b+1
  let m := x+4*k*N
  have h : b < m ∧ bound (2*k) b+b ≤ m ∧ bound (2*k) (b-2*k) ≤ m := by
    have := Nat.le_mul_of_pos_left N (by omega : 0<4*k)
    unfold m N at *
    omega
  have xm : x ≡ m [MOD 4*k] := by
    unfold m Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  have zm : z ≡ m-2*k [MOD 4*k] := by
    apply Nat.ModEq.add_right_cancel' (2*k)
    rw [Nat.sub_add_cancel (by omega)]
    exact ez.symm.trans xm
  have tm : t ≡ m-b [MOD 4*k] := by
    apply Nat.ModEq.add_right_cancel' b
    rw [Nat.sub_add_cancel (by omega)]
    exact et.symm.trans xm
  rw [sample_eq law hk ray (by omega) xm,
      sample_eq law hk (prev ray big) (by omega) (ey.symm.trans xm),
      sample_eq law hk ray (by omega) zm,sample_eq law hk ray (by omega) tm]
  exact EvenRay.options law (by omega) big h.1

private theorem ban (law : BCert.IsPSet L) (hk : 0<k) (ray : b%(2*k)=1) (big : 2*k<b)
    (ey : x ≡ y [MOD 4*k]) (old : sample L k (b-2*k) y) : ¬sample L k b x := by
  have ez : x ≡ x+2*k+2*k [MOD 4*k] := eq_add (p:=1) (q:=0) (by ring)
  have et : x ≡ x+(4*k-1)*b+b [MOD 4*k] := by
    apply eq_add (p:=b) (q:=0)
    rw [Nat.add_assoc x _ b,←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    ring
  exact fun h => ((rule law hk ray big ey ez et).mp h).1 old

set_option maxHeartbeats 1000000 in
theorem link (law : BCert.IsPSet L) (hk : 0<k) (ray : b%(2*k)=1) (big : 2*k<b) (r : ℕ) :
    Link k (column L k (b-2*k) r) (column L k b r) := by
  have odd : b%2=1 := by
    have h := Nat.mod_add_div b (2*k)
    rw [ray, Nat.mul_assoc] at h
    omega
  obtain ⟨m,hm⟩ : ∃ m, b=2*m+1 := ⟨b/2,by omega⟩
  have even (i : ℕ) : r+2*i*b ≡ r+2*i*(b-2*k) [MOD 4*k] := by
    apply eq_add (p:=0) (q:=i)
    obtain ⟨h,hb⟩ : ∃ h,b=h+2*k := ⟨b-2*k,by omega⟩
    rw [hb,Nat.add_sub_cancel]
    ring
  have lo (i : ℕ) :
      r+(2*i+1)*b ≡ r+(2*(k+i)+1)*(b-2*k) [MOD 4*k] := by
    apply eq_add (p:=m) (q:=k+i)
    obtain ⟨h,rfl⟩ : ∃ h, m=h+k := ⟨m-k,by omega⟩
    rw [hm,show 2*(h+k)+1-2*k=2*h+1 by omega]
    ring
  have up (i : ℕ) :
      r+(2*(k+i)+1)*b ≡ r+(2*i+1)*(b-2*k) [MOD 4*k] := by
    apply eq_add (p:=0) (q:=m+i+1)
    obtain ⟨h,rfl⟩ : ∃ h, m=h+k := ⟨m-k,by omega⟩
    rw [hm,show 2*(h+k)+1-2*k=2*h+1 by omega]
    ring
  constructor
  · intro i
    unfold column sample
    have e : r+(i+4*k)*b ≡ r+i*b [MOD 4*k] := eq_add (p:=0) (q:=b) (by ring)
    rw [show (r+(i+4*k)*b)%(4*k)=(r+i*b)%(4*k) from e]
  · intro j _
    exact ban law hk ray big (even j)
  · intro j _
    apply rule law hk ray big (lo j)
    · apply eq_add (p:=m+1) (q:=0)
      rw [hm]; ring
    · exact eq_add (p:=0) (q:=0) (by ring)
  · intro j _
    apply rule law hk ray big (even (k+j))
    · apply eq_add (p:=0) (q:=m)
      rw [hm]; ring
    · apply eq_add (p:=0) (q:=0)
      rw [Nat.add_assoc r _ b,←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  · intro j _
    apply rule law hk ray big (up j)
    · apply eq_add (p:=0) (q:=m)
      rw [hm]; ring
    · exact eq_add (p:=0) (q:=0) (by ring)

#print axioms link
end BCert.RaySymbolic
