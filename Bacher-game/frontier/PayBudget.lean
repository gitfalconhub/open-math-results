import PayGame

/-!
With a stable zero at every third residue modulo four, a forced
positive anywhere between two successive zeros gives two changes.
Pairing the remaining intervals starts from each marked interval.
-/
namespace BCert.Row12.Neighbors.Six.Extra.Pay
open Window
variable {L : Set Pos} {k a N t j n : ℕ}

theorem glue {m r d : ℕ} {v : Word} (p : r≤changes v a n)
    (q : d≤changes v (a+n) m) : r+d≤changes v a (n+m) := by
  unfold changes at *
  rw [splitCost (by omega : n≤n+m),Nat.add_sub_cancel_left]
  exact Nat.add_le_add p q

theorem raise {v : Word} (left : ¬v a) (right : ¬v (a+n))
    (loc : j≤n) (yes : v (a+j)) : 2≤changes v a n := by
  have start := (Anchor.parity _ _ _ left).mp yes
  have stop : ¬changes v a n%2=1 := fun p => right ((Anchor.parity _ _ _ left).mpr p)
  have m : changes v a j ≤ changes v a n := mono loc
  omega

theorem slot (tr : Tracks L k N) (law : IsPSet L) (lo : 19≤a)
    (fit : a+4≤N) (md : a%4=3) (ht : k/3-1≤t) (loc : j≤4)
    (yes : Travel.sample L k t (a+j)) :
    2≤changes (Travel.sample L k t) a 4 :=
  raise (tr.stableOdd law lo (by omega) md ht)
    (tr.stableOdd law (by omega) fit (by omega) ht) loc yes

theorem marked (tr : Tracks L k N) (law : IsPSet L) (lo : 19≤a)
    (fit : a+4≤N) (md : a%4=3) (ht : k/3-1≤t) (loc : j<4)
    (edge : kept L k (a+j)=1) :
    2≤changes (Travel.sample L k t) a 4 := by
  unfold kept at edge
  split at edge
  · rename_i h
    rcases h with l|r
    · exact slot (j:=j+1) tr law lo fit md ht (by omega)
        (by rw [←Nat.add_assoc];exact (l t ht).2)
    exact slot tr law lo fit md ht (by omega) (r t ht).1
  omega

theorem two (tr : Tracks L k N) (law : IsPSet L) (lo : 19≤a)
    (fit : a+8≤N) (md : a%4=3) (ht : k/3-1≤t) :
    2≤changes (Travel.sample L k t) a 8 := by
  have good := tr.six law (by omega : 21≤a+2) (by omega) (by omega)
  have support := le_trans good (kept_le _ _ _ _ ht)
  unfold changes at *
  rw [splitCost (by decide : 2≤8)]
  exact le_trans support (Nat.le_add_left _ _)

theorem pairs (tr : Tracks L k N) (law : IsPSet L) (lo : 19≤a)
    (fit : a+8*n≤N) (md : a%4=3) (ht : k/3-1≤t) :
    2*n≤changes (Travel.sample L k t) a (8*n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact glue (ih (by omega)) (two tr law (by omega) (by omega) (by omega) ht)

theorem odd (tr : Tracks L k N) (law : IsPSet L) (lo : 19≤a)
    (fit : a+8*n≤N) (md : a%4=3) (ht : k/3-1≤t)
    (first : 2≤changes (Travel.sample L k t) a 4) (hj : j<n)
    (later : 2≤changes (Travel.sample L k t) (a+4+8*j) 4) :
    2*n+2≤changes (Travel.sample L k t) a (8*n) := by
  have inner := pairs (n:=j) tr law (by omega : 19≤a+4) (by omega) (by omega) ht
  have tail := pairs (n:=n-1-j) tr law (by omega : 19≤a+4+8*j+4) (by omega) (by omega) ht
  have h := glue first (glue inner (glue later tail))
  rwa [show 4+(8*j+(4+8*(n-1-j)))=8*n by omega,
    show 2+(2*j+(2+2*(n-1-j)))=2*n+2 by omega] at h

theorem credited (tr : Tracks L k N) (law : IsPSet L) (lo : 19≤a)
    (fit : a+8*n≤N) (md : a%4=3) (ht : k/3-1≤t)
    (first : 2≤changes (Travel.sample L k t) a 4) (hj : j+2≤n)
    (credit : Credit L k (a+2+8*j)) :
    2*n+2≤changes (Travel.sample L k t) a (8*n) := by
  rcases credit with c|c|c
  · apply odd tr law lo fit md ht first (by omega : j<n)
    rw [show a+2+8*j+5=a+4+8*j+3 by omega] at c
    exact marked tr law (by omega) (by omega) (by omega) ht (by decide) c
  · apply odd tr law lo fit md ht first (by omega : j+1<n)
    rw [show a+2+8*j+13=a+4+8*(j+1)+3 by omega] at c
    exact marked tr law (by omega) (by omega) (by omega) ht (by decide) c
  apply odd tr law lo fit md ht first (by omega : j+1<n)
  rw [show a+2+8*j+10=a+4+8*(j+1)+0 by omega] at c
  exact marked tr law (by omega) (by omega) (by omega) ht (by decide) c

#print axioms credited
end BCert.Row12.Neighbors.Six.Extra.Pay
