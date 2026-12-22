import OddBoundWalk

/-!
# A bounded form of odd-row advancement
The propagation method follows yuka30240, Left to Solve note 2764544.
The arguments about the two masks are adapted from OddAdvance.lean.
-/
namespace BCert.OddRow.Bounded
open EvenRay (triple)
variable {L : Set Pos} {a b r J t : ℕ}

private theorem shift {w : ℕ} (cols : Bridge L a w J)
    (ew : w%2=0) (ht : J<t) (et : t%2=0) (k : ℕ) :
    triple L a w (t+2*w*k) ↔ triple L a w t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ev := (parity_add (r:=t) (by omega : (2*w)%2=0) k).trans et
    rw [Nat.mul_succ,show t+(2*w*k+2*w)=t+2*w*k+w+w by omega,
      cols.flip _ (by omega) (by omega),cols.flip _ (by omega) ev,not_not]
    exact ih

private theorem mask (oa : a%2=1) (ob : b%2=1) (lt : a<b) (cop : a.Coprime b)
    (cols : Bridge L a (b-a) J) (high : J<r+2*b-a) (odd : r%2=1) :
    ∃ k < b-a, triple L a (b-a) (r+(a+b)*k+2*b-a) := by
  obtain ⟨p,hp,ep,u,v⟩ := cols.both (J+1)
  let x := r+2*b-a
  have ex : x%2=0 := by unfold x;omega
  obtain ⟨q,hq,eq,w,same⟩ :
      ∃ q>J, q%2=0 ∧ triple L a (b-a) q ∧ x ≡ q [MOD 4] := by
    by_cases e : x%4=p%4
    · exact ⟨p,hp,ep,u,e⟩
    exact ⟨p+2,by omega,by omega,v,show x%4=(p+2)%4 by omega⟩
  obtain ⟨i,hi,con⟩ := align_half (by omega : 0<2*(b-a)) (by omega : 0<a+b)
    (by omega) (by omega) (same.of_dvd (small_gcd lt cop).1)
  let y := x+(a+b)*i
  have ey : y%2=0 := (parity_add (by omega : (a+b)%2=0) i).trans ex
  have hy : J<y := by unfold y x;omega
  have matchy : y ≡ q [MOD 2*(b-a)] := con
  obtain ⟨j,k,e⟩ := align (by omega : 0<2*(b-a)) (by omega : 0<2*(b-a))
    (by rw [Nat.gcd_self]; exact matchy : y ≡ q [MOD (2*(b-a)).gcd (2*(b-a))])
  refine ⟨i,by omega,?_⟩
  rw [show r+(a+b)*i+2*b-a=y by unfold y x;omega]
  apply (shift cols (by omega) hy ey j).mp
  rw [e]
  exact (shift cols (by omega) hq eq k).mpr w

/-- An explicit onset for the full odd rule. The seed may itself lie below
    J as long as the first two mask inputs clear J. -/
def cutoff (a b r : ℕ) := finish r (a+b) (2*b) (b-a) + a - 1

theorem advance (law : IsPSet L) (oa : a%2=1) (ob : b%2=1)
    (lt : a<b) (cop : a.Coprime b) (cols : Bridge L a (b-a) J)
    (hs : J<r+(a+b)) (hm : J<r+2*b-a) (odd : r%2=1) (hit : triple L a b r) :
    FromOdd L a b (cutoff a b r) := by
  have pa : 0<a := by omega
  have step (x : ℕ) (hx : r-1<x) (ox : x%2=1) (h : triple L a b x) :
      triple L a b (x+(a+b)) :=
    sum_move law pa lt (by omega) h (cols.gone.2 _ (by omega) (by omega))
  have extra (x : ℕ) (hx : r-1<x) (ox : x%2=1) (h : triple L a b x) :
      ∃ k < b-a, triple L a b (x+2*b+(a+b)*k) := by
    obtain ⟨k,small,w⟩ := mask oa ob lt cop cols (by omega : J<x+2*b-a) ox
    have xk := walk (by omega : (a+b)%2=0) hx ox h step k
    have odd' := (parity_add (r:=x) (by omega : (a+b)%2=0) k).trans ox
    refine ⟨k,small,?_⟩
    rw [show x+2*b+(a+b)*k=x+(a+b)*k+2*b by omega]
    exact long_move law pa lt (by omega) xk (cols.gone.2 _ (by omega) (by omega)) w
  have tall := cover (by omega : 0<a+b) (by omega : 0<2*b)
    (by omega) (by omega) (small_gcd lt cop).2 step extra (by omega) odd hit
  intro n hn
  unfold cutoff at hn
  have hp : 0 < finish r (a+b) (2*b) (b-a) := by unfold finish;omega
  constructor
  · intro yes
    by_contra even
    have bad := excludeA law pa (by omega : 0<n-a) (tall (n-a) (by omega) (by omega))
    rw [Nat.sub_add_cancel (by omega)] at bad
    exact bad yes
  exact tall n (by omega)

#print axioms advance
end BCert.OddRow.Bounded
