import RouteGame
import RisePrior

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

namespace Track

open Row12 Row12.Powers Row12.Warm Row12.UnitRows Row12.Progression
variable {L : Set Pos} {k a x n : Nat}

theorem compare {f g : Word} (le : x ≤ stop k a)
    (h : ∀ t, x+2*k+1≤t → t < stop k a+2*k+1 → f t → g t) :
    charge L k a n x f ≤ charge L k a n x g := by
  suffices ∀ m, m ≤ stop k a-x →
      price f (2*k) x m (select L k a n) ≤ price g (2*k) x m (select L k a n) from
    this _ (by omega)
  intro m
  unfold price
  induction m with
  | zero => simp [total]
  | succ m ih =>
    intro z
    rw [total,total]
    apply Nat.add_le_add (ih (by omega))
    apply Nat.mul_le_mul_left
    by_cases q : f (x+m+2*k+1)
    · simp [Runs.bit,q,h _ (by omega) (by omega) q]
    simp [Runs.bit,q]

def high (L : Set Pos) (k a n x : Nat) :=
  early L k a n x + charge L k a n x (test (field L) (2*k))

def losses (L : Set Pos) (k a n x : Nat) :=
  charge L k a n x (stopTest (field L) (2*k))

theorem squeeze (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (hn : n<k)
    (hx : 2*k+5≤x) (le : x ≤ stop k a) :
    early L k a n x ≤ changes (Ends.atHeap L k) a n + losses L k a n x ∧
    changes (Ends.atHeap L k) a n ≤ high L k a n x := by
  have d := local_identity law hk ha hn (by omega) le
  have b : charge L k a n x (birth (field L) (2*k)) ≤
           charge L k a n x (test (field L) (2*k)) :=
    compare le (fun _ lo _ v => screen (secondLaws law) (by omega) (by omega) v)
  have q : charge L k a n x (stoppedAt (field L) (2*k)) ≤ losses L k a n x :=
    compare le (fun _ lo _ v => stopped (secondLaws law) (by omega) (by omega) v.1 v.2)
  unfold high
  omega

theorem enough (law : IsPSet L) (c : Nat)
    (low : ∀ p, c < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        ∃ x a n, 2*k+5≤x ∧ x ≤ stop k a ∧ 1≤a ∧ a+n<k ∧ k≤n^2 ∧
          10 * high L k a n x < 3*n) : Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := nearThird law none 2 3 (c+5)
  obtain ⟨t,ht,x,a,n,hx,le,ha,fit,wide,ok⟩ := low p (by omega) hp o m hm
  have hk : 5 ≤ p^(m*t+1) := le_trans (by omega : 5 ≤ p)
    (Nat.le_self_pow (by omega : m*t+1 ≠ 0) p)
  have h := bs t ht a n ha fit wide
  rw [←sameCount] at h
  have z := (squeeze law hk ha (by omega : n<p^(m*t+1)) hx le).2
  omega

#print axioms compare
#print axioms squeeze
#print axioms enough
end Track
end
end BCert.RiseTransfer
