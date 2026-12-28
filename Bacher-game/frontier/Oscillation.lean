import RareGame

/-!
Conditional lower bounds on alternations of any fixed length, on
each parity of start separately. The answer at an even site is one.
-/
namespace BCert.Row12.Powers
open BCert.Box Progression UnitRows Finset
open scoped Classical
variable {L : Set Pos} {D : ℕ}

def orderedAt (y : ℕ → Prop) (h r : ℕ) :=
  ∀ z, z<h → (y (r+z) ↔ (r+z)%2=0)

noncomputable def orderedCount (y : ℕ → Prop) (h c a n : ℕ) :=
  ((Ico a (a+2*n)).filter fun r => r%2=c ∧ r+h≤a+2*n ∧ orderedAt y h r).card

def ManyOrdered (L : Set Pos) (k D h K : ℕ) :=
  ∀ a n c, 1≤a → a+2*n≤k → k≤(2*n)^D → c<2 →
    K*n ≤ (K+1)*2^h*orderedCount (Ends.atHeap L k) h c a n

theorem orderedClass (law : IsPSet L) (none : ¬Family) (base : Course) :
    ∃ s : Course, s.finer base ∧
    ∀ D : ℕ, ∃ m : ℕ, 0 < m ∧
    ∀ h K : ℕ, 2 ≤ h → ∃ B : ℕ, ∀ p, B < p → p.Prime → s.has p →
      ∀ t, 0 < t → ManyOrdered L (p^(m*t+1)) D h K := by
  obtain ⟨s,sub,absent⟩ := emptyCourse none base
  refine ⟨s,sub,?_⟩
  intro D
  let d := D+1
  have hd : 0 < d := by unfold d;omega
  let q := s.m.totient * (2*D+1)
  have hq : 2*D+1 ≤ q := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr s.positive)
  refine ⟨q*d,Nat.mul_pos (by omega) hd,?_⟩
  intro h K hh
  obtain ⟨B,count⟩ := parityPatterns K d hd (fun _ : Fin h => true) hh
  refine ⟨B+5,?_⟩
  intro p gt hp mem t ht
  let j := q*t
  have hj : 2*D+1 ≤ j := le_trans hq (Nat.le_mul_of_pos_right q ht)
  have eq : q*d*t+1=j*d+1 := by unfold j;ring
  rw [eq]
  have dv : s.m.totient ∣ j := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have good := retained (d:=d) s mem dv
  let k := p^(j*d+1)
  have small : (p^(j+2))^D < k := by
    unfold k
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right hp.one_lt
    unfold d
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega
  have wide {n : ℕ} (length : k ≤ n^D) : p^(j+2) ≤ n := by
    by_contra bad
    have h := Nat.pow_le_pow_left (show n ≤ p^(j+2) by omega) D
    omega
  have pk : 5 ≤ k := le_trans (by omega : 5≤p) (Nat.le_self_pow (by omega) _)
  have hk : k%2=1 := Nat.odd_iff.mp (Nat.odd_iff.mpr mem.2.1).pow
  have miss := absent _ good
  intro a n c ha fit length hc
  apply le_trans (count hp mem.2.1 (by omega) (by omega : 0 < j) (wide length) a c hc)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro r hr
  obtain ⟨u,par⟩ := mem_filter.mp hr
  obtain ⟨w,ends,mark⟩ := mem_filter.mp u
  have site := mem_Ico.mp w
  refine mem_filter.mpr ⟨w,par,ends,?_⟩
  intro z hz
  have yes := (mark ⟨z,hz⟩).mpr rfl
  exact parity law hk pk miss (by omega) (by omega) yes

theorem family_from_ordered (law : IsPSet L) (D b : ℕ)
    (find : ∀ m, 0 < m → ∃ h K, 2 ≤ h ∧ ∀ p, b < p → p.Prime → p%2=1 →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        ∃ a n c, 1≤a ∧ a+2*n≤k ∧ k≤(2*n)^D ∧ c<2 ∧
          (K+1)*2^h*orderedCount (Ends.atHeap L k) h c a n < K*n) :
    Family := by
  by_contra none
  obtain ⟨s,_,rows⟩ := orderedClass law none ⟨1,1,0,by decide,by decide,by decide⟩
  obtain ⟨m,pm,allH⟩ := rows D
  obtain ⟨h,K,hh,check⟩ := find m pm
  obtain ⟨B,test⟩ := allH h K hh
  obtain ⟨p,gt,hp,mem⟩ := s.primes (b+B)
  obtain ⟨t,ht,a,n,c,ha,fit,wide,hc,less⟩ := check p (by omega) hp mem.2.1
  exact (not_lt.mpr (test p (by omega) hp mem t ht a n c ha fit wide hc)) less

#print axioms orderedClass
#print axioms family_from_ordered
end BCert.Row12.Powers
