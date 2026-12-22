import OddSteps
import OddMiddle

/- The S and 2b moves and the two-stage residue coverage follow
   yuka30240's propagation criterion (Left to Solve, note 2764544).
   Here the desired parity is odd. OddAdjacent supplies both mask classes. -/
namespace BCert.OddRow
open EvenRay (triple options)
variable {L : Set Pos} {a b J r : ℕ}

theorem sum_move (law : IsPSet L) (pa : 0<a) (lt : a<b) (pr : 0<r)
    (hit : triple L a b r) (open' : ¬triple L a (b-a) (r+(a+b))) :
    triple L a b (r+(a+b)) := by
  rw [options law pa lt (by omega : b<r+(a+b)),
    show r+(a+b)-a=r+b by omega, show r+(a+b)-b=r+a by omega]
  exact ⟨open',excludeD law (by omega) pr hit,excludeA law pa pr hit⟩

theorem long_move (law : IsPSet L) (pa : 0<a) (lt : a<b) (pr : 0<r)
    (hit : triple L a b r) (open' : ¬triple L a (b-a) (r+2*b))
    (mask : triple L a (b-a) (r+2*b-a)) : triple L a b (r+2*b) := by
  rw [options law pa lt (by omega : b<r+2*b),show r+2*b-b=r+b by omega]
  exact ⟨open',fun h => ((options law pa lt (by omega : b<r+2*b-a)).mp h).1 mask,
    excludeD law (by omega) pr hit⟩

private theorem align_mask (oa : a%2=1) (ob : b%2=1) (lt : a<b)
    (cop : a.Coprime b) (cols : Bridge L a (b-a) J) (odd : r%2=1) :
    ∃ k, triple L a (b-a) (r+(a+b)*k+2*b-a) := by
  obtain ⟨p,hp,ep,u,v⟩ := cols.both (J+1)
  let x := r+2*b-a
  have ex : x%2=0 := by unfold x; omega
  obtain ⟨q,hq,eq,w,same⟩ :
      ∃ q>J, q%2=0 ∧ triple L a (b-a) q ∧ x ≡ q [MOD 4] := by
    by_cases e : x%4=p%4
    · exact ⟨p,hp,ep,u,e⟩
    exact ⟨p+2,by omega,by omega,v,show x%4=(p+2)%4 by omega⟩
  have g := (small_gcd lt cop).1
  obtain ⟨i,j,e⟩ := align (by omega : 0<a+b) (by omega : 0<2*(b-a)) (same.of_dvd g)
  have all (k : ℕ) : triple L a (b-a) (q+2*(b-a)*k) := by
    induction k with
    | zero => simpa using w
    | succ k ih =>
      have ev : (q+2*(b-a)*k)%2=0 := (parity_add (by omega : (2*(b-a))%2=0) k).trans eq
      rw [Nat.mul_succ,show q+(2*(b-a)*k+2*(b-a))=q+2*(b-a)*k+(b-a)+(b-a) by omega,
        cols.flip _ (by omega) (by omega),cols.flip _ (by omega) ev,not_not]
      exact ih
  refine ⟨i,?_⟩
  rw [show r+(a+b)*i+2*b-a=x+(a+b)*i by unfold x; omega,e]
  exact all j

theorem advance (law : IsPSet L) (oa : a%2=1) (ob : b%2=1)
    (lt : a<b) (cop : a.Coprime b) (cols : Bridge L a (b-a) J)
    (hr : J<r) (odd : r%2=1) (hit : triple L a b r) :
    ∃ N, FromOdd L a b N := by
  have pa : 0<a := by omega
  have step (x : ℕ) (hx : J<x) (ox : x%2=1) (h : triple L a b x) :
      triple L a b (x+(a+b)) :=
    sum_move law pa lt (by omega) h (cols.gone.2 _ (by omega) (by omega))
  have extra (x : ℕ) (hx : J<x) (ox : x%2=1) (h : triple L a b x) :
      ∃ k, triple L a b (x+2*b+(a+b)*k) := by
    obtain ⟨k,w⟩ := align_mask oa ob lt cop cols ox
    have xk := walk (by omega : (a+b)%2=0) hx ox h step k
    have odd' := (parity_add (by omega : (a+b)%2=0) k).trans ox
    refine ⟨k,?_⟩
    rw [show x+2*b+(a+b)*k=x+(a+b)*k+2*b by omega]
    exact long_move law pa lt (by omega) xk (cols.gone.2 _ (by omega) (by omega)) w
  obtain ⟨T,hT⟩ := odd_reach (by omega : 0<a+b) (by omega : 0<2*b)
    (by omega) (by omega) (small_gcd lt cop).2 step extra hr odd hit
  refine ⟨T+a,?_⟩
  intro n hn
  constructor
  · intro yes
    by_contra even
    have bad := excludeA law pa (by omega : 0<n-a) (hT (n-a) (by omega) (by omega))
    rw [Nat.sub_add_cancel (by omega)] at bad
    exact bad yes
  exact hT n (by omega)

#print axioms sum_move
#print axioms long_move
#print axioms advance
end BCert.OddRow
