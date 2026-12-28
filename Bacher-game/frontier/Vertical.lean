import BandSignals
import Flux
import Routing

/-!
Route a change to a distinct vertical edge. The preceding-row bound
combines different cut times in a single interval. Its right side
can be read before computing row i.
-/
namespace BCert.Second
open BCert.Window BCert.Window.Flux
open Classical
noncomputable section

variable {p : Field} {i t r a n T : Nat} {u : Nat → Nat}

def stop (m : Nat) (c : Nat → Nat → Nat) (t r : Nat) :=
  if r<m then c t r else 0

def debt (p : Field) (i t r : Nat) :=
  births (band p i) t r - price p i t r

/-- A last change allowed to slide to the preceding edge requires
    a genuine downward transition at that edge. -/
theorem short (l : Laws p) (d : DLaw p) (hi : 6 ≤ i) (hr : 1 ≤ r)
    (endpt : 2*(r+1)<i) (ht : 2 ≤ t) :
    debt p i t r ≤ dropCost p i t (r-1) := by
  unfold debt births
  split
  · rename_i h
    rcases viaEdge l d hi hr endpt ht h.1 h.2.1 h.2.2 with v|v <;> omega
  omega

theorem localRoute (l : Laws p) (d : DLaw p) (hi : 6 ≤ i)
    (endpt : 2*(r+2)<i) (ht : 2 ≤ t) :
    births (band p i) t r + debt p i t (r+1) ≤ price p i t r + debt p i t r := by
  by_cases y : band p i t (r+1)
  · have free : births (band p i) t r = 0 := by
      unfold births
      rw [if_neg (fun h => h.2.2 y)]
    have prev := short l d hi (by omega : 1 ≤ r+1) endpt ht
    rw [Nat.add_sub_cancel] at prev
    rw [free]
    unfold price
    omega
  have no : debt p i t (r+1) = 0 := by
    unfold debt births
    rw [if_neg (fun h => y h.1)]
    exact Nat.zero_sub _
  rw [no]
  unfold debt
  omega

theorem sourceBound (l : Laws p) (d : DLaw p) (hi : 6 ≤ i)
    (ha : 1 ≤ a) (fit : 2*(a+n)<i) (pos : 1 ≤ n)
    (cuts : ∀ r, a ≤ r → r < a+n → 1 ≤ u r ∧ u r ≤ T)
    (inc : ∀ r, a ≤ r → r+1 < a+n → u r ≤ u (r+1)) :
    total (sky u T (births (band p i))) a n ≤
      total (sky u T (price p i)) a n + after (dropCost p i) T (u a) (a-1) := by
  have bound : ∀ r, a ≤ r → r < a+n → ∀ t, u r < t → t ≤ T →
      births (band p i) t r + stop (a+n) (debt p i) t (r+1) ≤
        price p i t r + stop (a+n) (debt p i) t r := by
    intro r lo h t low _
    have z := (cuts r lo h).1
    unfold stop
    rw [if_pos h]
    split
    · exact localRoute l d hi (by omega) (by omega)
    unfold debt
    omega
  have v := route inc bound
  have w : sky u T (stop (a+n) (debt p i)) a ≤ after (dropCost p i) T (u a) (a-1) := by
    apply total_pt
    intro s low _
    have h := (cuts a (Nat.le_refl _) (by omega)).1
    unfold stop
    rw [if_pos (show a<a+n by omega)]
    exact short l d hi ha (by omega) (by omega)
  exact Nat.le_trans v (Nat.add_le_add_left w _)

/-- The two endpoints of this edge are forced to zero at the cut. -/
def joint (p : Field) (i t r : Nat) : Nat :=
  if 2 ≤ t ∧ Pulse p i t r ∧ Pulse p i t (r+1) then 0 else 1

theorem cutPrice (l : Laws p) (hi : 6 ≤ i) (hr : 1 ≤ r) (fit : 2*(r+1)<i) :
    delta (band p i t) r ≤ joint p i t r := by
  unfold joint
  split
  · rename_i h
    have a := pulseOff l hi hr (by omega) h.1 h.2.1
    have b := pulseOff l hi (by omega) fit h.1 h.2.2
    simp [delta,iff_of_false a b]
  unfold delta
  split <;> omega

theorem missCost (l : Laws p) (hi : 6 ≤ i) (hr : 1 ≤ r) (fit : 2*r<i) (ht : 2 ≤ t) :
    misses (band p i) t r ≤ hole p i t r := by
  unfold hole
  split
  · rename_i e
    have h := freeStep l hi hr fit ht e
    unfold misses
    rw [if_neg (fun g => g.2 (h g.1))]
    exact Nat.zero_le _
  unfold misses
  split <;> omega

theorem double (f : Nat → Nat) (a n : Nat) :
    total (fun s => 2*f s) a n = 2*total f a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih,Nat.mul_add]

/-- Cost involving only the preceding row and a chosen increasing cut. -/
def vertical (p : Field) (i : Nat) (u : Nat → Nat) (T a n : Nat) :=
  total (fun r => joint p i (u r) r) a n +
    2*(total (sky u T (price p i)) a n + after (dropCost p i) T (u a) (a-1)) +
    after (hole p i) T (u a) a

theorem verticalBound (l : Laws p) (d : DLaw p) (hi : 6 ≤ i)
    (ha : 1 ≤ a) (fit : 2*(a+n)<i)
    (cuts : ∀ r, a ≤ r → r < a+n → 1 ≤ u r ∧ u r ≤ T)
    (inc : ∀ r, a ≤ r → r+1 < a+n → u r ≤ u (r+1)) :
    changes (band p i T) a n +
      2*total (sky u T (losses (band p i))) a n ≤ vertical p i u T a n := by
  by_cases zero : n=0
  · subst n
    exact Nat.zero_le _
  have sep (t r : Nat) (ht : 1 ≤ t) (_ : t < T) (lo : a ≤ r) (_ : r ≤ a+n) :=
    apart l hi (by omega : 1 ≤ r) ht
  have eq := monotoneBalance sep cuts inc
  have start : total (fun r => delta (band p i (u r)) r) a n ≤
      total (fun r => joint p i (u r) r) a n :=
    total_pt (fun _ _ _ => cutPrice l hi (by omega) (by omega))
  have old := sourceBound l d hi ha fit (by omega) cuts inc
  have side : after (misses (band p i)) T (u a) a ≤ after (hole p i) T (u a) a := by
    apply total_pt
    intro s low _
    have first := (cuts a (Nat.le_refl _) (by omega)).1
    exact missCost l hi ha (by omega) (by omega)
  rw [total_sum,double] at eq
  unfold vertical sky at *
  unfold after at *
  omega

#print axioms sourceBound
#print axioms cutPrice
#print axioms missCost
#print axioms verticalBound
end
end BCert.Second
