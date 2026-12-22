import RayShape
import Reflect
import Scaling

namespace BCert.RaySeed
open PairWindow

variable {L : Set BCert.Pos} {k n j : ℕ}

def Flat (L : Set BCert.Pos) (k : ℕ) : Prop :=
  ∀ n, 0<n → n<k → (pair k n ∈ L ↔ k%2=0)

def Listed (k : ℕ) : Prop := k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=7

theorem one (law : BCert.IsPSet L) (hk : 0<k) : pair k 1 ∈ L ↔ k%2=0 := by
  rw [PairWindow.swap]
  simpa using (PairWindow.scaled_pair law (by decide : 0<1) hk)

theorem almost (law : BCert.IsPSet L) (hk : 1<k) : pair k (k-1) ∈ L ↔ k%2=0 := by
  have sub := PairWindow.subtract law 1 (k-1) (by decide) (by omega)
  rw [show 1+(k-1)=k by omega,PairWindow.swap 1 (k-1)] at sub
  rw [sub,show (pair (k-1) 1 ∉ L) ↔ ¬((k-1)%2=0) from not_congr (one law (by omega))]
  omega

theorem p34 (law : BCert.IsPSet L) : pair 3 4 ∈ L := by
  rw [PairWindow.swap]
  exact (almost law (show 1<4 by decide)).mpr (by decide)

theorem p53 (law : BCert.IsPSet L) : pair 5 3 ∈ L := by
  apply (PairWindow.subtract law 2 3 (by decide) (by decide)).mpr
  rw [Two.pair_two law (by decide)]
  decide

theorem p127 (law : BCert.IsPSet L) : pair 12 7 ∈ L := by
  apply (PairWindow.subtract law 5 7 (by decide) (by decide)).mpr
  rw [PairWindow.swap]
  exact fun h => (PairWindow.subtract law 2 5 (by decide) (by decide)).mp h
    ((Two.pair_two law (by decide)).mpr (by decide))

theorem p83 (law : BCert.IsPSet L) : pair 8 3 ∉ L :=
  fun h => (PairWindow.subtract law 5 3 (by decide) (by decide)).mp h (p53 law)

theorem listed_flat (law : BCert.IsPSet L) (list : Listed k) : Flat L k := by
  intro n hn nk
  by_cases e : n=1
  · subst n
    exact one law (by omega)
  by_cases e' : n=k-1
  · subst n
    exact almost law (by omega)
  by_cases e2 : n=2
  · subst n
    rw [PairWindow.swap,Two.pair_two law (by omega)]
    unfold Listed at list
    omega
  unfold Listed at list
  have eq : k=7 := by omega
  subst k
  refine iff_of_false ?_ (by decide)
  rcases (show n=3 ∨ n=4 ∨ n=5 by omega) with rfl|rfl|rfl
  · intro h
    have a := (PairWindow.subtract law 4 3 (by decide) (by decide)).mp h
    rw [PairWindow.swap] at a
    exact a (p34 law)
  · exact fun h => (PairWindow.subtract law 3 4 (by decide) (by decide)).mp h (p34 law)
  · exact fun h => (PairWindow.subtract law 2 5 (by decide) (by decide)).mp h
      ((Two.pair_two law (by decide)).mpr (by decide))

theorem twice (law : BCert.IsPSet L) (x y : ℕ) :
    pair (2*x) (2*y) ∈ L ↔ pair x y ∈ L := by
  simpa [pair] using (BacherScaling.scale_iff (by decide : 0<2) law (pair x y))

private theorem odd_list (law : BCert.IsPSet L) (f : Flat L k) (odd : k%2=1) :
    k=1 ∨ k=3 ∨ k=7 := by
  by_cases sm : k<5
  · omega
  have no (n : ℕ) (hn : 0<n) (nk : n<k) : pair k n ∉ L := fun p => by
    have := (f n hn nk).mp p
    omega
  have lift (n x : ℕ) (hn : 0<n) (nk : n<k) (hx : 0<x)
      (p : pair x n ∈ L) (h : k%(2*n)=x) : False := by
    have e := Nat.mod_add_div k (2*n)
    rw [h] at e
    apply no n hn nk
    have q := (PairWindow.shift_pair law hn hx (k/(2*n))).mpr p
    rwa [e] at q
  have m4 : k%4=3 := by
    have h := no 2 (by decide) (by omega)
    rw [PairWindow.swap,Two.pair_two law (by omega)] at h
    omega
  have m8 : k%8=7 := by
    by_contra h
    exact lift 4 3 (by decide) (by omega) (by decide) (p34 law) (by omega)
  by_cases big : 12<k
  · have u : k%6≠5 := lift 3 5 (by decide) (by omega) (by decide) (p53 law)
    have v := no 6 (by decide) (by omega)
    rw [PairWindow.swap,RayGap.pair_six law (by omega)] at v
    unfold RayGap.Allowed at v
    have w : k%24≠7 :=
      lift 12 7 (by decide) big (by decide) (by rw [PairWindow.swap];exact p127 law)
    omega
  omega

private theorem even_list (law : BCert.IsPSet L) (hk : 0<k)
    (f : Flat L k) (even : k%2=0) : k=2 ∨ k=4 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨j,rfl⟩ : ∃ j,k=2*j := ⟨k/2,by omega⟩
    by_cases onej : j=1
    · omega
    have all (n : ℕ) (hn : 0<n) (nj : n<j) : pair j n ∈ L :=
      (twice law j n).mp ((f _ (by omega) (by omega)).mpr even)
    have ev : j%2=0 := (one law (by omega)).mp (all 1 (by decide) (by omega))
    have fr : Flat L j := fun n hn nj => iff_of_true (all n hn nj) ev
    rcases ih j (by omega) (by omega) fr ev with e|e
    · omega
    subst j
    exact (p83 law ((f 3 (by decide) (by decide)).mpr even)).elim

theorem flat_iff (law : BCert.IsPSet L) (hk : 0<k) : Flat L k ↔ Listed k := by
  refine ⟨fun f => ?_,listed_flat law⟩
  unfold Listed
  by_cases even : k%2=0
  · have := even_list law hk f even
    omega
  have := odd_list law f (by omega)
  omega

#print axioms flat_iff
end BCert.RaySeed
