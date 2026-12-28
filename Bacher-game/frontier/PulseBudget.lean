import GuardWave
import GuardSlab
import Routing

/-!
An unconditional charge for variation. The input cutoff may differ
at each site. A seed followed by no earlier-row obstruction certifies
its answer. Charge each affected edge at most once.
-/
namespace BCert.Second.Trace
open Classical BCert.Window
noncomputable section

def seed (p : Field) (i T : Nat) (cut : Nat → Nat) (r : Nat) :=
  ∃ t, 2≤t ∧ t<T ∧ t%2=1 ∧ cut r≤t+1 ∧ spike p i t r ∧ lit p i (t+1) r

def hit (p : Field) (i T : Nat) (cut : Nat → Nat) (r : Nat) :=
  ∃ s, cut r<s ∧ s≤T ∧ shock p (i-1) (atX i s r-1)

def paid (y bad : Word) (r : Nat) := y r ∧ ¬bad r

def still (u : Word) (r : Nat) : Nat := if u r ∧ u (r+1) then 1 else 0
def touched (u : Word) (r : Nat) : Nat := if u r ∨ u (r+1) then 1 else 0

variable {p : Field} {i a n r T t N : Nat} {cut : Nat → Nat}

theorem safe_seed (l : Laws p) (hi : 4≤i) (hr : 1≤r)
    (start : seed p i T cut r) (ok : ¬hit p i T cut r) : LastOdd p i T r := by
  obtain ⟨u,b,e,o,k,g,x⟩ := start
  exact reaches l hi hr b e o g x (fun s lo up w => ok ⟨s,by omega,up,w⟩)

/-- A true answer on each certified site gives an upper bound
without tracking any changes on the unknown sites separately. -/
theorem adjacent {f y : Word} (cert : ∀ r, a≤r → r≤a+n → y r → f r) :
    changes f a n + total (still y) a n ≤ n := by
  induction n with
  | zero => simp [changes,total]
  | succ n ih =>
    have small := ih (fun r lo up => cert r lo (by omega))
    have step : delta f (a+n) + still y (a+n) ≤ 1 := by
      unfold delta still
      by_cases g : y (a+n) ∧ y (a+n+1)
      · have eq := iff_of_true (cert _ (by omega) (by omega) g.1) (cert _ (by omega) (by omega) g.2)
        rw [if_pos eq,if_pos g]
        decide
      rw [if_neg g]
      split <;> omega
    unfold changes at small ⊢
    rw [total,total]
    omega

theorem paid_loss {y bad : Word} (a n : Nat) :
    total (still y) a n ≤ total (still (paid y bad)) a n + total (touched bad) a n := by
  rw [← total_sum]
  apply total_pt
  intro r _ _
  unfold still paid touched
  by_cases e : bad r ∨ bad (r+1)
  · simp only [if_pos e]
    split <;> omega
  have x : ¬bad r := fun z => e (.inl z)
  have z : ¬bad (r+1) := fun q => e (.inr q)
  simp [x,z]

theorem budget (l : Laws p) (hi : 6≤i) (ha : 1≤a) (fit : 2*(a+n)<i)
    (ev : T%2=0) (cut : Nat → Nat) :
    changes (band p i T) a n + total (still (seed p i T cut)) a n ≤
      n + total (touched (hit p i T cut)) a n := by
  have charge := paid_loss (y:=seed p i T cut) (bad:=hit p i T cut) a n
  have hard : changes (band p i T) a n +
      total (still (paid (seed p i T cut) (hit p i T cut))) a n ≤ n := by
    apply adjacent
    intro r lo up x
    exact lastOdd_yes l hi (by omega) (by omega) ev
      (safe_seed l (by omega) (by omega) x.1 x.2)
  omega

theorem slab_flat (l : Laws p) (hi : 6 ≤ i) (ha : 1 ≤ a) (fit : 2*(a+n) < i)
    (ht : 4 ≤ t) (ev : t%2=0)
    (start : ∀ r, a ≤ r → r ≤ a+n+N → lit p i t r)
    (anchor : ∀ j, 1 ≤ j → j ≤ N → lit p i (t+2*j) a)
    (safe : ∀ j, 1 ≤ j → j ≤ N → ∀ r, a < r → r ≤ a+n+N-j →
      ¬shock p (i-1) (atX i (t+2*j) r-1))
    (pulse : ∀ r, a ≤ r → r ≤ a+n → spike p i (t-1) r) :
    changes (band p i (t+2*N)) a n = 0 := by
  have one := slab_yes l hi ha fit ht ev start anchor safe pulse
  have q := adjacent (a:=a) (n:=n) (y:=fun _ => True) (f:=band p i (t+2*N))
    (fun r lo up _ => one r lo up)
  have rep (n : Nat) : total (still (fun _ => True)) a n = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [total,ih];simp [still]
  rw [rep] at q
  omega

#print axioms safe_seed
#print axioms adjacent
#print axioms paid_loss
#print axioms budget
#print axioms slab_flat
end
end BCert.Second.Trace
