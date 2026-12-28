import Windows
namespace BCert.Window
open Classical
noncomputable section

/-!
A site is regular if a one can only be lost, and if a first loss
after a current one has an old zero to its right. On an interval
of regular sites a solid run cannot split between surviving ones.
-/

def Regular (w : Nat → Word) (u N r : Nat) :=
  ∀ t, u≤t → t<N →
    (w (t+1) r → w t r) ∧
    (w (t+1) (r-1) → w t r → w t (r+1) → w (t+1) r)

variable {w : Nat → Word} {u N r a b n : Nat} {bad : Word}

theorem back (h : Regular w u N r) (v : w N r) {s : Nat}
    (hu : u ≤ s) (hs : s ≤ N) : w s r := by
  have all (j : Nat) (le : j ≤ N-s) : w (N-j) r := by
    induction j with
    | zero => exact v
    | succ j ih =>
      have old := ih (by omega)
      have eq : N-j=N-(j+1)+1 := by omega
      rw [eq] at old
      exact (h (N-(j+1)) (by omega) (by omega)).1 old
  have f := all (N-s) (by omega)
  rwa [show N-(N-s)=s by omega] at f

theorem intact (hu : u≤N)
    (reg : ∀ j, a≤j → j≤b → Regular w u N j)
    (left : w N a) (right : w N b)
    (initial : ∀ j, a≤j → j≤b → w u j) :
    ∀ j, a≤j → j≤b → w N j := by
  have hist (q : Nat) (lo : u ≤ q) (hi : q ≤ N) :
      ∀ j, a≤j → j≤b → w q j := by
    induction lo with
    | refl => exact initial
    | @step m hm ih =>
      have up : u≤m := hm
      have next : m+1≤N := hi
      have prev := ih (by omega)
      intro j hj hj'
      induction hj with
      | refl => exact back (reg a (by omega) hj') left (by omega) next
      | @step i ha ih' =>
        have low : a≤i := ha
        by_cases e : i+1=b
        · rw [show i.succ=b from e]
          exact back (reg b (by omega) (by omega)) right (by omega) next
        have ok := (reg (i+1) (by omega) (by omega)) m up (by omega)
        exact ok.2 (ih' (by omega)) (prev _ (by omega) (by omega)) (prev _ (by omega) (by omega))
  exact hist N hu (by omega)

/-- Each suspect edge is counted just once, even if both its sites
    misbehave many times. An unaffected edge pays its old change. -/
def price (initial bad : Word) (x : Nat) :=
  if bad x ∨ bad (x+1) then 2 else delta initial x

theorem cost (hu : u≤N) (good : ∀ i, a≤i → i≤a+n → ¬bad i → Regular w u N i) :
    Pays (w N) a n (price (w u) bad) := by
  intro l m h lm mh hn p q s
  let c := price (w u) bad
  apply Classical.byContradiction
  intro small
  change ¬total c a l + 2 ≤ total c a h at small
  have low (i : Nat) (li : l≤i) (ih : i<h) : c (a+i)<2 := by
    have f := edge (a:=a) (c:=c) ih
    have g := mono (a:=a) (c:=c) li
    omega
  have clean (i : Nat) (li : l≤i) (ih : i<h) : ¬(bad (a+i) ∨ bad (a+i+1)) := by
    intro dirty
    have f := low i li ih
    rw [show c (a+i)=2 by exact if_pos dirty] at f
    omega
  have reg (j : Nat) (lj : a+l≤j) (jh : j≤a+h) : Regular w u N j := by
    apply good j (by omega) (by omega)
    by_cases d : j=a+h
    · have f := clean (h-1) (by omega) (by omega)
      rw [show j=a+(h-1)+1 by omega]
      exact fun t => f (Or.inr t)
    have f := clean (j-a) (by omega) (by omega)
    rw [show j=a+(j-a) by omega]
    exact fun t => f (Or.inl t)
  have advance (j : Nat) (lo : l≤j) (hi : j≤h) :
      total c a j + changes (w u) a l = total c a l + changes (w u) a j := by
    induction lo with
    | refl => rfl
    | @step i hli ih =>
      have li : l≤i := hli
      have id : c (a+i) = delta (w u) (a+i) := if_neg (clean i li (by omega))
      have g := ih (by omega)
      unfold changes at g ⊢
      simp only [total,id]
      omega
  have f := advance h (by omega) (by omega)
  have left := back (reg (a+l) (by omega) (by omega)) p (Nat.le_refl u) hu
  have right := back (reg (a+h) (by omega) (by omega)) s (Nat.le_refl u) hu
  have inside (j : Nat) (jl : a+l≤j) (jh : j≤a+h) : w u j := by
    let i := j-a
    have a1 : l≤i := by unfold i;omega
    have a2 : i≤h := by unfold i;omega
    have b1 : changes (w u) a l ≤ changes (w u) a i := mono a1
    have b2 : changes (w u) a i ≤ changes (w u) a h := mono a2
    rw [show j=a+i by unfold i;omega]
    by_cases e : changes (w u) a i = changes (w u) a l
    · exact (constant a1 e).mp left
    exact (constant a2 (by omega : changes (w u) a h = changes (w u) a i)).mpr right
  exact q (intact hu reg p s inside (a+m) (by omega) (by omega))

theorem window (hu : u≤N) (good : ∀ i, a≤i → i≤a+n → ¬bad i → Regular w u N i) :
    changes (w N) a n ≤ total (price (w u) bad) a n +
      (if w N a then 0 else 1) + (if w N (a+n) then 0 else 1) :=
  paid (cost hu good)

#print axioms intact
#print axioms cost
#print axioms window
end
end BCert.Window
