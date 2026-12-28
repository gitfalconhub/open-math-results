import TwinCourse

/-! Determinant certificates at the two ends, at unit spacing. -/
namespace BCert.Row12.Ends
open Progression UnitRows PairWindow
variable {L : Set Pos} {k c r n z w : ℕ}

/-- An even inverse in the canonical interval makes a marked site. -/
theorem certified (law : IsPSet L) (odd : k%2=1) (pr : 0<r) (rk : r<k)
    (u : r.Coprime k) (ev : w%2=0) (pw : 0<w) (wk : w<k)
    (cong : w*r ≡ 1 [MOD k]) : Marked L k r := by
  obtain ⟨a,b,ak,_,det,mark⟩ := markDet law odd pr rk u
  have eq : a*r ≡ 1 [MOD k] := by
    rw [det,Nat.mul_comm b k]
    exact Nat.ModEq.modulus_mul_add
  have same := Nat.ModEq.cancel_right_of_coprime (show k.gcd r=1 from u.symm)
    (eq.trans cong.symm)
  have lt : a < k := by
    by_contra ne
    have h : a=k := by omega
    rw [h] at same
    change k%k=w%k at same
    rw [Nat.mod_self,Nat.mod_eq_of_lt wk] at same
    omega
  exact mark.mpr ((same.eq_of_lt_of_lt lt wk).symm ▸ ev)

/-- If both possible future rows are units after the proposed shift,
    a missing protected entry forces the marked bit. -/
theorem dictated (law : IsPSet L) (odd : (k+c)%2=1) (no : ¬ Entry L k c)
    (l : z.Coprime (k+c)) (u : (z+2).Coprime (k+c))
    (mk : Marked L (k+c) (z+c)) :
    Probe L 1 (k+c) (z+c) ↔ (z+c)%2=0 := by
  obtain ⟨pr,_,_,win⟩ := mk
  constructor
  · intro bit
    by_contra ne
    have ro : (z+c)%2=1 := by omega
    exact no ⟨z,z+c,l,u,Nat.ModEq.rfl,pr,ro,win.mpr ro,bit⟩
  intro ev
  by_contra ne
  have eq : z+c+(k+c) ≡ z+c [MOD k+c] := by
    change (z+c+(k+c))%(k+c)=(z+c)%(k+c)
    rw [Nat.add_mod_right]
  obtain ⟨a,b⟩ := toggle law (by omega : 0<k+c) pr
  exact no ⟨z,_,l,u,eq,by omega,by omega,a.mpr (fun h => by have := win.mp h;omega),
    b.mpr ne⟩

/-- On k+1 divisible by 2r and by r+2, the left test works from r=2. -/
theorem atLeft (law : IsPSet L) (odd : k%2=1) (no : ¬ Entry L k 0)
    (pr : 2≤r) (rk : r<k) (a : 2*r ∣ k+1) (b : r+2 ∣ k+1) :
    Probe L 1 k r ↔ r%2=0 := by
  have u : (k+1).Coprime k := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have l := Nat.Coprime.of_dvd_left (dvd_trans (dvd_mul_left _ _) a) u
  apply dictated law odd no l (Nat.Coprime.of_dvd_left b u)
  obtain ⟨m,hm⟩ := a
  have eq : 2*m*r=k+1 := by rw [hm];ring
  have lo := Nat.mul_le_mul_left (2*m) pr
  have pm : 0<2*m := by
    by_contra h
    rw [show 2*m=0 by omega,Nat.zero_mul] at eq
    omega
  refine certified law odd (by omega) rk l (by omega : 2*m%2=0) pm (by omega) ?_
  change 2*m*r ≡ 1 [MOD k]
  rw [eq]
  change (k+1)%k=1%k
  rw [Nat.add_mod_left]

/-- The right test includes offset one. -/
theorem atRight (law : IsPSet L) (odd : k%2=1) (no : ¬ Entry L k 2)
    (pr : 1≤r) (rk : r<k) (a : 2*r ∣ k+1) (b : r+2 ∣ k+1) :
    Probe L 1 (k+2) (k+2-r) ↔ r%2=1 := by
  have u : (k+1).Coprime (k+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have l := Nat.Coprime.of_dvd_left (dvd_trans (dvd_mul_left _ _) a) u
  have ul : (k-r).Coprime (k+2) := by
    rw [show k-r=k+2-(r+2) by omega]
    exact (Nat.coprime_self_sub_left (by omega)).mpr (Nat.Coprime.of_dvd_left b u)
  have ur : (k-r+2).Coprime (k+2) := by
    rw [show k-r+2=k+2-r by omega]
    exact (Nat.coprime_self_sub_left (by omega)).mpr l
  obtain ⟨m,hm⟩ := a
  have eq : 2*m*r=k+1 := by rw [hm];ring
  have lo := Nat.mul_le_mul_left (2*m) pr
  have pm : 0<2*m := by
    by_contra h
    rw [show 2*m=0 by omega,Nat.zero_mul] at eq
    omega
  have det : 2*m*(k-r+2) ≡ 1 [MOD k+2] := by
    have h : 2*m*(k-r+2)+(k+1)=2*m*(k+2) := by
      rw [← eq,← Nat.mul_add,show k-r+2+r=k+2 by omega]
    have h' : 2*m*(k-r+2)= (k+2)*(2*m-1)+1 := by
      have pos := Nat.mul_pos pm (show 0<k-r+2 by omega)
      rw [Nat.mul_comm (k+2) (2*m-1),Nat.sub_mul,Nat.one_mul]
      omega
    rw [h']
    exact Nat.ModEq.modulus_mul_add
  have ok : (k+2)%2=1 := by omega
  have mk := certified law ok (by omega : 0<k-r+2) (by omega) ur
    (by omega : 2*m%2=0) pm (by omega) det
  have bit := dictated law ok no ul ur mk
  rw [show k+2-r=k-r+2 by omega,bit]
  omega

#print axioms certified
#print axioms dictated
#print axioms atLeft
#print axioms atRight
end BCert.Row12.Ends

/-!
If there is no infinite family with every pair of additions good, the
actual words of rows k and k+2 have long alternating segments at their
opposite ends, simultaneously and at spacing one. There is a whole
reduced progression for each requested width. Neither row is scaled.
-/
namespace BCert.Row12.Ends
open Progression
variable {L : Set Pos} {k n b : ℕ}

/-- The common center k+1 is a multiple of every 2r up to 2(n+2). -/
def Aligned (k n : ℕ) := ∀ r, 0<r → r≤n+2 → 2*r ∣ k+1

def Twin (L : Set Pos) (k n : ℕ) : Prop :=
  (∀ r, 2≤r → r≤n → (Probe L 1 k r ↔ r%2=0)) ∧
  (∀ r, 1≤r → r≤n → (Probe L 1 (k+2) (k+2-r) ↔ r%2=1))

def start (n b : ℕ) : Course :=
  let m := 2*(n+2).factorial
  have p : 0 < m := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  ⟨m,m-1,n+b+6,p,dvd_mul_right _ _,
    (Nat.coprime_self_sub_left p).mpr (Nat.coprime_one_left _),
    by rw [show m-1+2=m+1 by omega];exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)⟩

theorem align (h : (start n b).has k) : Aligned k n := by
  let m := 2*(n+2).factorial
  have p : 0 < m := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  have e : k ≡ m-1 [MOD m] := h.2
  have f := e.add_right 1
  rw [Nat.sub_add_cancel p] at f
  have g : m ∣ k+1 := Nat.modEq_zero_iff_dvd.mp (by
    change (k+1)%m=0%m
    change (k+1)%m=m%m at f
    simpa using f)
  intro r hr rn
  exact dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.dvd_factorial hr rn)) g

theorem twins (law : IsPSet L) (none : ¬Family) (n b : ℕ) :
    ∃ s : Course, ∀ k, s.has k → n+b+6<k ∧ Aligned k n ∧ Twin L k n := by
  obtain ⟨s,sub,h⟩ := both law none (start n b)
  refine ⟨s,fun k hk => ?_⟩
  have big : n+b+6<k := (sub k hk).1
  have a := align (sub k hk)
  have o := Course.odd hk
  obtain ⟨left,right⟩ := h k hk
  have cop (r : ℕ) (rn : r≤n) : r+2 ∣ k+1 :=
    dvd_trans (dvd_mul_left _ _) (a (r+2) (by omega) (by omega))
  exact ⟨big,a,
    fun r pr rn => atLeft law o left pr (by omega) (a _ (by omega) (by omega)) (cop r rn),
    fun r pr rn => atRight law o right pr (by omega) (a _ (by omega) (by omega)) (cop r rn)⟩

/-- The common center of the two rows can be arbitrarily large.
    Either end, separately, may be required to be a prime row. -/
theorem primeRows (law : IsPSet L) (none : ¬Family) (n b : ℕ) :
    ∃ s : Course, (∀ k, s.has k → n+b+6<k ∧ Aligned k n ∧ Twin L k n) ∧
      ∀ u : ℕ, (∃ k>u, s.has k ∧ k.Prime) ∧ (∃ k>u, s.has k ∧ (k+2).Prime) := by
  obtain ⟨s,ok⟩ := twins law none n b
  refine ⟨s,ok,fun u => ?_⟩
  obtain ⟨p,bp,pp,ep⟩ := Nat.forall_exists_prime_gt_and_modEq (s.cut+u+2) s.pos.ne' s.left
  obtain ⟨q,bq,pq,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (s.cut+u+2) s.pos.ne' s.right
  have cancel : q-2 ≡ s.a [MOD s.m] := by
    apply Nat.ModEq.add_right_cancel' 2
    rwa [Nat.sub_add_cancel (by omega : 2≤q)]
  exact ⟨⟨p,by omega,⟨by omega,ep⟩,pp⟩,
    ⟨q-2,by omega,⟨by omega,cancel⟩,by rwa [Nat.sub_add_cancel (by omega : 2≤q)]⟩⟩

/-- One violation in each indicated course suffices. -/
theorem family_of_breaks (law : IsPSet L) (n b : ℕ) (test : ∀ s : Course,
    (∀ k, s.has k → n+b+6<k ∧ Aligned k n) → ∃ k, s.has k ∧ ¬ Twin L k n) :
    Family := by
  by_contra none
  obtain ⟨s,ok⟩ := twins law none n b
  obtain ⟨k,h,fail⟩ := test s (fun j hj => ⟨(ok j hj).1,(ok j hj).2.1⟩)
  exact fail (ok k h).2.2

#print axioms twins
#print axioms primeRows
#print axioms family_of_breaks
end BCert.Row12.Ends
