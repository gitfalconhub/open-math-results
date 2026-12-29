import ExtraBudget

/-!
Count separate intervals whose first and last sites are retained zeros.
An odd lower bound on retained edges rounds up for actual changes.
The joins and pair counts are local forms of the ExtraBudget lemmas.
-/
namespace BCert.Row12.Neighbors.Six.Extra.Anchor
open Window
variable {L : Set Pos} {k a N j n t : ℕ}

private theorem join {l m n r : ℕ} {f : ℕ → ℕ}
    (h : l≤total f a n) (g : r≤total f (a+n) m) :
    l+r≤total f a (n+m) := by
  rw [splitCost (l:=n) (by omega : n≤n+m),Nat.add_sub_cancel_left]
  exact Nat.add_le_add h g

private theorem pairs (tr : Tracks L k N) (law : IsPSet L) (lo : 21≤a)
    (mod : a%4=1) (fit : a+8*j≤N) : 2*j≤total (kept L k) a (8*j) := by
  cases j with
  | zero => omega
  | succ j =>
    have p := tr.persistent (m:=j) law lo (by omega) mod
    exact le_trans p (mono (by omega))

private theorem lone (h : retained L k a) : 2≤total (kept L k) a 4 := by
  have := retained.cost h
  simp only [total,Nat.add_zero]
  omega


theorem oddGap (tr : Tracks L k N) (law : IsPSet L)
    (lo : 21≤a) (md : a%4=1) (fit : a+8*n≤N)
    (first : retained L k a) (hj : j<n) (later : retained L k (a+4+8*j)) :
    2*n+2 ≤ total (kept L k) a (8*n) := by
  have inner := pairs tr law (by omega : 21≤a+4) (by omega) (by omega : a+4+8*j≤N)
  have rest := pairs tr law (by omega : 21≤a+4+8*j+4) (by omega)
    (by omega : a+4+8*j+4+8*(n-1-j)≤N)
  have sum := join (lone first) (join inner (join (lone later) rest))
  rwa [show 4+(8*j+(4+8*(n-1-j)))=8*n by omega,
    show 2+(2*j+(2+2*(n-1-j)))=2*n+2 by omega] at sum

theorem gain (tr : Tracks L k N) (law : IsPSet L)
    (lo : 21≤a) (md : a%4=1) (fit : a+8*n≤N)
    (first : retained L k a) (hj : j+2≤n) (credit : Credit L k (a+8*j)) :
    2*n+1 ≤ total (kept L k) a (8*n) := by
  by_cases p : retained L k (a+8*j+4)
  · rw [show a+8*j+4=a+4+8*j by omega] at p
    exact le_trans (by omega : 2*n+1≤2*n+2) (oddGap tr law lo md fit first (by omega) p)
  by_cases q : retained L k (a+8*j+12)
  · rw [show a+8*j+12=a+4+8*(j+1) by omega] at q
    exact le_trans (by omega : 2*n+1≤2*n+2) (oddGap tr law lo md fit first (by omega) q)
  have left := pairs (j:=j) tr law lo md (by omega)
  have mid := credit16 tr law (by omega) (by omega) (by omega) credit p q
  have tail := pairs tr law (by omega : 21≤a+8*j+16) (by omega)
    (by omega : a+8*j+16+8*(n-2-j)≤N)
  have sum := join left (join mid tail)
  rwa [show 8*j+(16+8*(n-2-j))=8*n by omega,
    show 2*j+(5+2*(n-2-j))=2*n+1 by omega] at sum

theorem parity (v : Word) (a n : ℕ) (left : ¬v a) :
    (v (a+n) ↔ changes v a n % 2=1) := by
  unfold changes
  induction n with
  | zero => simp [total,left]
  | succ n ih =>
    rw [total,show a+n.succ=a+n+1 by omega]
    by_cases p : v (a+n)
    · have one := ih.mp p
      by_cases q : v (a+n+1)
      · rw [show delta v (a+n)=0 by simp [delta,p,q],Nat.add_zero]
        exact iff_of_true q one
      rw [show delta v (a+n)=1 by simp [delta,p,q]]
      exact iff_of_false q (by omega)
    have zero : ¬total (delta v) a n % 2=1 := fun h => p (ih.mpr h)
    by_cases q : v (a+n+1)
    · rw [show delta v (a+n)=1 by simp [delta,p,q]]
      exact iff_of_true q (by omega)
    rw [show delta v (a+n)=0 by simp [delta,p,q],Nat.add_zero]
    exact iff_of_false q zero

theorem segment (tr : Tracks L k N) (law : IsPSet L)
    (lo : 21≤a) (md : a%4=1) (fit : a+8*n≤N)
    (first : retained L k a) (last : retained L k (a+8*n))
    (hj : j+2≤n) (credit : Credit L k (a+8*j)) (ht : k/3-1≤t) :
    2*n+2 ≤ changes (Travel.sample L k t) a (8*n) := by
  have h := le_trans (gain tr law lo md fit first hj credit) (kept_le _ _ _ _ ht)
  have off : ¬changes (Travel.sample L k t) a (8*n)%2=1 :=
    fun eq => (last t ht).1 ((parity _ _ _ (first t ht).1).mpr eq)
  omega

theorem block36 (tr : Tracks L k N) (law : IsPSet L)
    (fit : a+120≤N) (md : a%120=45) (h : Block L k a)
    (middle : retained L k (a+56)) (ht : k/3-1≤t) :
    36 ≤ changes (Travel.sample L k t) a 120 := by
  have left := segment (n:=7) (j:=3) tr law (by omega) (by omega)
    (by omega) h.first middle (by decide) h.west ht
  have right := segment (n:=6) (j:=1) tr law (by omega) (by omega)
    (by omega) middle h.left (by decide) h.east ht
  have last := pairs (j:=1) tr law (by omega : 21≤a+112) (by omega) (by omega)
  have held := join (lone h.left) (join (lone h.right) last)
  have tail := le_trans held (kept_le _ _ _ _ ht)
  unfold changes at *
  exact join left (join right tail)

#print axioms oddGap
#print axioms gain
#print axioms parity
#print axioms segment
#print axioms block36
end BCert.Row12.Neighbors.Six.Extra.Anchor
