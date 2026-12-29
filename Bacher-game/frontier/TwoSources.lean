import DropTrace

/-!
A drop can use either of two neighboring edges on the second input.
There is no double-counting since drops cannot be consecutive.
-/
namespace BCert.Window.Directed
open Runs Classical
variable {f z y : Word} {a n r : Nat}

theorem drops_more (f : Word) (a n : Nat) :
    drops f a (n+1)=drops f a n + bit (dropAt f (a+n)) := by
  unfold drops
  rw [total]

theorem two_sources (ha : 1≤a)
    (trace : ∀ r, a≤r → r<a+n → dropAt f r →
      dropAt z r ∨ dropAt y r ∨ dropAt y (r-1)) :
    drops f a n ≤ drops z a n + drops y (a-1) (n+1) := by
  induction n using Nat.strongRecOn with
  | ind j ih =>
    cases j with
    | zero => simp [drops,total]
    | succ m =>
      have one := ih m (by omega) (fun r lo hi => trace r lo (by omega))
      rw [drops_more,drops_more z,drops_more y _ (m+1)]
      by_cases hit : dropAt f (a+m)
      · have marks := trace _ (by omega) (by omega) hit
        have on : bit (dropAt f (a+m))=1 := by simp [bit,hit]
        rcases marks with left|mid|right
        · have : bit (dropAt z (a+m))=1 := by simp [bit,left]
          omega
        · have : bit (dropAt y (a-1+(m+1)))=1 := by
            rw [show a-1+(m+1)=a+m by omega]
            simp [bit,mid]
          omega
        have used : bit (dropAt y (a-1+m))=1 := by
          rw [show a-1+m=a+m-1 by omega]
          simp [bit,right]
        rw [drops_more y _ m]
        cases m with
        | zero =>
          have h : drops f a 0=0 := by simp [drops,total]
          omega
        | succ t =>
          have skip : ¬dropAt f (a+t) := fun p => p.2 hit.1
          have off : bit (dropAt f (a+t))=0 := by simp [bit,skip]
          have two := ih t (by omega) (fun r lo hi => trace r lo (by omega))
          rw [drops_more f a t,drops_more z a t]
          omega
      have no : bit (dropAt f (a+m))=0 := by simp [bit,hit]
      omega

theorem two_variation (ha : 1≤a)
    (trace : ∀ r, a≤r → r<a+n → dropAt f r →
      dropAt z r ∨ dropAt y r ∨ dropAt y (r-1)) :
    changes f a n + bit (f a) ≤
      2*(drops z a n + drops y (a-1) (n+1)) + bit (f (a+n)) := by
  rw [drop_formula]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (two_sources ha trace)) (Nat.le_refl _)

#print axioms two_sources
#print axioms two_variation
end BCert.Window.Directed
