import NoSplit
import Hollows

/-!
A spatial bound on the variation of the ordinary answer word.
Every affected edge contributes at most two, regardless of how many
odd-odd entries contribute or how many times they occur.
-/
namespace BCert.Row12.Warm
open Travel Early Progression Finset
open BCert.Window
open scoped Classical
variable {L : Set Pos} {k n r u a d : ℕ}

theorem nextOne (law : IsPSet L) (hn : 1≤n) (hr : 1≤r) (fit : r+n+1≤k)
    (free : ¬Mark L k n r)
    (x : Travel.sample L k (n+1) (r-1))
    (y : Travel.sample L k n r) (c : Travel.sample L k n (r+1)) :
    Travel.sample L k (n+1) r := by
  by_contra neg
  have m := quiet law hn hr fit free
  have bounds := mid_bound (r:=r) hn (by omega : 3≤k)
  have u := slot_mid k n r
  have v := slot_old k n r
  have d : 4*(2*k)+2 ≤ slot k (n+1) r := by
    have w := Nat.mul_le_mul_left (2*k) (show 4 ≤ 2*(n+1) by omega)
    unfold slot
    omega
  have q : ((slot k (n+1) r-1)/(2*k))%2=0 := by
    rw [slot,show 2*k*(2*(n+1))+2*r-1=2*k*(2*(n+1))+(2*r-1) by omega,
      Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
    omega
  have q' : ((slot k (n+1) r-2)/(2*k-1))%2=0 := by
    rw [slot,show 2*k*(2*(n+1))+2*r-2=(2*k-1)*(2*(n+1))+(2*n+2*r) by
      rw [Nat.sub_mul,Nat.one_mul]
      have g := Nat.mul_le_mul_right (2*(n+1)) (show 1 ≤ 2*k by omega)
      omega,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
    omega
  have s : slot k (n+1) r-2*k=mid k n r := by omega
  have z := Second.retainZero (secondLaws law) (by omega) d q q'
    (by rw [s];exact fun e => m.1 (.inl e)) (by rw [s];exact m.2)
    (by rw [show slot k (n+1) r-2=slot k (n+1) (r-1) by unfold slot;omega];exact x)
    neg (by rw [show slot k (n+1) r-2*(2*k)+2=slot k n (r+1) by unfold slot;ring_nf;omega];exact c)
  rw [show slot k (n+1) r-2*(2*k)=slot k n r by omega] at z
  exact z y

/-- A site whose intervening columns contain a listed odd-odd outcome
    at least once, beginning with the update from u to u+1. -/
def touched (L : Set Pos) (k u r : ℕ) :=
  ∃ n, u≤n ∧ n<horizon k ∧ Mark L k n r

theorem regular (law : IsPSet L) (hu : 1≤u) (hr : 1≤r) (fit : r+horizon k≤k)
    (clear : ¬touched L k u r) :
    Regular (Travel.sample L k) u (horizon k) r := by
  intro n l h
  have free : ¬Mark L k n r := fun m => clear ⟨n,l,h,m⟩
  exact ⟨carryOne law (by omega) hr (by omega) free,
    nextOne law (by omega) hr (by omega) free⟩

theorem sameCount (v : Word) (a d : ℕ) :
    changes v a d = Ends.edges v a (a+d) := by
  induction d with
  | zero => simp [changes,total,Ends.edges]
  | succ d ih =>
    have de : changes v a (d+1) = changes v a d + delta v (a+d) := rfl
    have ie : Finset.Ico a (a+(d+1)) = insert (a+d) (Finset.Ico a (a+d)) := by
      ext x
      simp only [Finset.mem_insert,Finset.mem_Ico]
      omega
    rw [de,ih,Ends.edges,Ends.edges,ie,Finset.filter_insert]
    have ne : a+d ∉ (Finset.Ico a (a+d)).filter fun t => ¬(v t ↔ v (t+1)) := by simp
    by_cases eq : v (a+d) ↔ v (a+d+1)
    · rw [if_neg (not_not.mpr eq),delta,if_pos eq,Nat.add_zero]
    rw [if_pos eq,card_insert_of_notMem ne,delta,if_neg eq]

theorem ordinary (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (d : ℕ) :
    Ends.edges (Probe L 1 k) a (a+d) =
      changes (Travel.sample L k (horizon k)) a d := by
  rw [sameCount,Ends.edges,Ends.edges]
  congr 1
  apply filter_congr
  intro r h
  obtain ⟨l,_⟩ := mem_Ico.mp h
  rw [quick law hk (by omega),quick law hk (by omega)]

/-- The earlier comparison row may be chosen separately for each
    observation window. An edge that has no incident witness pays
    only its earlier contribution to variation. -/
theorem edgeBound (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (fit : a+d+horizon k≤k)
    (hu : 1≤u) (ub : u≤horizon k) :
    Ends.edges (Probe L 1 k) a (a+d) ≤
      Window.total (price (Travel.sample L k u) (touched L k u)) a d +
        (if Probe L 1 k a then 0 else 1) + (if Probe L 1 k (a+d) then 0 else 1) := by
  have g (i : ℕ) (l : a ≤ i) (h : i≤a+d) (cl : ¬touched L k u i) :=
    regular law hu (by omega : 1 ≤ i) (by omega) cl
  have e := Window.window ub g
  rw [quick law hk ha,quick law hk (by omega)] at e
  rw [ordinary law hk ha]
  exact e

/-- The only two transitions which have to be charged. -/
def event (w : ℕ → Word) (n r : ℕ) :=
    (w (n+1) r ∧ ¬w n r) ∨
    (w (n+1) (r-1) ∧ ¬w (n+1) r ∧ w n r ∧ w n (r+1))

def active (L : Set Pos) (k u r : ℕ) :=
  ∃ n, u≤n ∧ n<horizon k ∧ Mark L k n r ∧ event (Travel.sample L k) n r

theorem effective (law : IsPSet L) (hu : 1≤u) (hr : 1≤r) (fit : r+horizon k≤k)
    (clear : ¬active L k u r) :
    Regular (Travel.sample L k) u (horizon k) r := by
  intro n l h
  by_cases m : Mark L k n r
  · refine ⟨?_,?_⟩
    · intro z
      by_contra x
      exact clear ⟨n,l,h,m,Or.inl ⟨z,x⟩⟩
    intro x y z
    by_contra p
    exact clear ⟨n,l,h,m,Or.inr ⟨x,p,y,z⟩⟩
  exact ⟨carryOne law (by omega) hr (by omega) m,
    nextOne law (by omega) hr (by omega) m⟩

theorem activeBound (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (fit : a+d+horizon k≤k)
    (hu : 1≤u) (ub : u≤horizon k) :
    Ends.edges (Probe L 1 k) a (a+d) ≤
      Window.total (price (Travel.sample L k u) (active L k u)) a d +
        (if Probe L 1 k a then 0 else 1) + (if Probe L 1 k (a+d) then 0 else 1) := by
  have g (i : ℕ) (l : a ≤ i) (h : i≤a+d) (cl : ¬active L k u i) :=
    effective law hu (by omega : 1 ≤ i) (by omega) cl
  have e := Window.window ub g
  rw [quick law hk ha,quick law hk (by omega)] at e
  rw [ordinary law hk ha]
  exact e

#print axioms activeBound
#print axioms nextOne
#print axioms regular
#print axioms sameCount
#print axioms edgeBound
end BCert.Row12.Warm
