import RightGeometry

/-! The signed variation inequality for all the ordinary game rows.
Both ends of the interval and the observation time are arbitrary. -/
namespace BCert.RightFlow
open Window Window.Directed Window.Runs Row12 Row12.Warm Row12.Crossing
open Second Second.Gap
variable {L : Set Pos} {k a n s t T e : Nat}

theorem valid (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k)
    (ht : 1 ≤ t) (top : t < T) :
    Valid (frame (word L k a) (prior L k a) n T t)
      (frame (word L k a) (prior L k a) n T (t+1)) (test L k a t) n := by
  constructor
  · intro e u
    exact excluded law hk (by omega) (trail.start u).2
  · intro e lt drop aux free
    have b := band_ok hk ht (by omega : 1 ≤ a+e) (by omega : a+e<k)
    have b' := band_ok hk ht (by omega : 1 ≤ a+e+1) (by omega : a+e+1<k)
    rw [step_mid] at b'
    have no : ¬ spark (prior L k a) (t+1) e :=
      fun h => aux (here top lt drop h)
    change dropAt (word L k a (t+1)) e at drop
    change ¬ word L k a t (e+1) ∧ odd (field L) (2*k) (mid k t (a+e))
    simp only [spark,prior_eq,←Nat.add_assoc a e 1,step_mid] at no
    simp only [dropAt,word,←out_eq,←Nat.add_assoc a e 1,step_mid] at drop
    rw [word,←old_eq,←Nat.add_assoc,step_mid]
    exact ordinary (secondLaws law) (Powers.dRule law) (by omega)
      b b' drop.1 drop.2 no free
  · intro e _ safe free
    change odd (field L) (2*k) (mid k t (a+(e+1))) at safe
    rw [←Nat.add_assoc,step_mid] at safe
    exact Classical.byContradiction fun z => free (.inl ⟨z,safe⟩)
  · intro e lt off on miss safe
    have b := band_ok hk ht (by omega : 1 ≤ a+e) (by omega : a+e<k)
    have b' := band_ok hk ht (by omega : 1 ≤ a+e+1) (by omega : a+e+1<k)
    rw [step_mid] at b'
    have sm := Second.Falling.unrestricted_seam (secondLaws law) (by omega)
      b (by omega) (by unfold mid;rw [Nat.mul_assoc 2 k];omega)
    change odd (field L) (2*k) (mid k t (a+(e+1))) at safe
    rw [←Nat.add_assoc,step_mid] at safe
    change ¬ word L k a (t+1) e at off
    change word L k a (t+1) (e+1) at on
    change ¬ word L k a t (e+1) at miss
    rw [word,←out_eq] at off
    rw [word,←out_eq,←Nat.add_assoc,step_mid] at on
    rw [word,←old_eq,←Nat.add_assoc,step_mid] at miss
    exact birth (secondLaws law) (Powers.dRule law) (by omega)
      b b' sm off on miss safe

theorem true_flow (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k)
    (hs : 1 ≤ s) :
    sound (word L k a) (prior L k a) (test L k a) n T s :=
  fun _ l h => valid law hk ha fit (hs.trans l) h

#print axioms valid
#print axioms true_flow
end BCert.RightFlow
