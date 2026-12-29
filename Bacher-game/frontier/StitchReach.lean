import StitchBand

namespace BCert.Stitch
open Second Window

/-- The only restriction on an initial state is no adjacent ones in
    the 2n+1 columns of the selected tile. -/
def free (n : Nat) (u : Word) :=
  ∀ j, j<2*n → u j → ¬u (j+1)

/-- At each stage the relevant part of the word consists of offsets
    0 through 2n. Offsets outside the tile may be padded arbitrarily. -/
def Reach (p : Field) (i a n t : Nat) : Nat → Word → Prop
  | 0, u => free n u
  | m+1, u =>
    let v := start i a (t+m+1)
    ∃ w x y, Reach p i a n t m w ∧ mode p i v x y ∧
      ∀ j, j≤2*n → (u j ↔ (scan p i v w x y j).top)

/-- The last closed pass gives the requested even-quotient reading. -/
def Reading (p : Field) (i a n t m : Nat) (f : Word) :=
  let v := start i a (t+m+1)
  ∃ w x y, Reach p i a n t m w ∧ mode p i v x y ∧
    ∀ j, j≤n → (f (a+j) ↔ (scan p i v w x y (2*j)).lower)

variable {p : Field} {i a n t m : Nat}

theorem initial (l : Laws p) (hi : 4≤i) (n t : Nat) :
    free n (raw p i a t) := by
  intro j _ x y
  unfold raw at x y
  have lt : i < first i a t + (j+1) := by unfold first;omega
  have h := ((l.e (by omega) lt).mp y).2.1
  rw [show first i a t+(j+1)-1=first i a t+j by omega] at h
  exact h x

theorem onePass (l : Laws p) (d : DLaws p)
    (hi : 4≤i) (ha : 1≤a) (hn : 2*(a+n)<i) (t : Nat) :
    let v := start i a (t+1)
    ∃ x y, mode p i v x y ∧ ∀ j, j≤2*n →
      Correct p i (v+j) (scan p i v (raw p i a t) x y j) := by
  have h := grid hi ha hn t
  let v := start i a (t+1)
  obtain ⟨x,y,mo,hxy⟩ := three d hi h.start (raw p i a t)
    (p.E i (v-1)) (pick p i (v+i))
  refine ⟨x,y,mo,fun j le => ?_⟩
  rw [←hxy]
  exact sound l d h (fun u _ => by rw [back];rfl) le

theorem allPasses (l : Laws p) (d : DLaws p)
    (hi : 4≤i) (ha : 1≤a) (hn : 2*(a+n)<i) (t m : Nat) :
    Reach p i a n t m (raw p i a (t+m)) := by
  induction m with
  | zero => exact initial l hi n t
  | succ m ih =>
    obtain ⟨x,y,mo,eq⟩ := onePass l d hi ha hn (t+m)
    refine ⟨_,x,y,ih,mo,fun j le => ?_⟩
    have b := (eq j le).2.1
    rw [show start i a (t+m+1)+j+i=first i a (t+m+1)+j by unfold first;omega] at b
    exact b.symm

theorem covered (l : Laws p) (d : DLaws p)
    (hi : 4≤i) (ha : 1≤a) (hn : 2*(a+n)<i) (t m : Nat) :
    Reading p i a n t m (readout p i (t+m+1)) := by
  obtain ⟨x,y,mo,eq⟩ := onePass l d hi ha hn (t+m)
  refine ⟨_,x,y,allPasses l d hi ha hn t m,mo,fun j le => ?_⟩
  have b := (eq (2*j) (by omega)).1
  rw [show start i a (t+m+1)+2*j=start i (a+j) (t+m+1) by unfold start;omega] at b
  exact b.symm

#print axioms initial
#print axioms onePass
#print axioms allPasses
#print axioms covered
end BCert.Stitch
