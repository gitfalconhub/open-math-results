import ClassPrimes

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! Numerical conclusion for almost all progression classes.
The common modulus and exceptional classes are shared by all the
labels. The prime sequence for each label may be different. -/
open Row12 Row12.Progression
variable {L : Set Pos} {d a H T : ℕ}

def frequent (L : Set Pos) (l : Label) (d a H T : ℕ) :=
  ∃ D : ℕ, 0<D ∧ ∀ C, ∃ p, C<p ∧ Nat.Prime p ∧ ∀ t : ℕ, 0<t → ∃ x,
      (cellAt d a).has x ∧ l.row x = stride l d a * p^(D*t*3+1) ∧
      rate L (stride l d a) (p^(D*t*3+1)) H T

theorem example_class (law : IsPSet L) (goal : 0<H) (size : 0<T) (l : Label)
    (hd : 0<d)
    (all : ∀ x, (cellAt d a).has x → required L l d x (accuracy H T)) :
    frequent L l d a H T := by
  obtain ⟨C,lower⟩ := numeric law goal size
  obtain ⟨D,pd,g⟩ := subsequence l hd a
  refine ⟨D,pd,?_⟩
  intro limit
  obtain ⟨p,gt,hp,seq⟩ := g (limit+C+5)
  refine ⟨p,by omega,hp,?_⟩
  intro t pt
  obtain ⟨x,hx,eq,n⟩ := seq t
  refine ⟨x,hx,eq,lower p (D*t) _ hp (by omega) (Nat.mul_pos pd pt) ?_⟩
  have ba : 0 < stride l d a := Nat.gcd_pos_of_pos_left _ (lt_of_le_of_lt (Nat.zero_le _) (l.large a))
  have big : 5≤l.row x := by
    rw [eq]
    exact le_trans (by omega : 5≤p) (le_trans (Nat.le_self_pow (by omega) p)
      (Nat.le_mul_of_pos_left _ ba))
  have e := (all x hx big).1.1
  change accuracy H T * number (error L (stride l d x) (l.row x / stride l d x))
    (l.row x / stride l d x) < l.row x / stride l d x at e
  rw [n,eq,Nat.mul_div_cancel_left _ ba] at e
  exact e

theorem almost_all {ι : Type} [Fintype ι] (law : IsPSet L) (none : ¬Family)
    (labels : ι → Label) (H T B : ℕ) (goal : 0<H) (size : 0<T) (hb : 0<B) :
    ∃ M, 0<M ∧ ∀ d, 0<d → M ∣ d → ∃ skip : ℕ → Prop,
      B*number skip d < d ∧ ∀ a, a<d → ¬skip a → ∀ i,
        frequent L (labels i) d a H T := by
  have pos : 0 < accuracy H T := by
    unfold accuracy
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) size
  obtain ⟨M,hm,f⟩ := simultaneous law none labels (accuracy H T) B pos hb
  refine ⟨M,hm,?_⟩
  intro d hd dvd
  obtain ⟨skip,u,w⟩ := f d hd dvd
  exact ⟨skip,u,fun a ha no i => example_class law goal size (labels i)
    hd (fun x hx => w a ha no x hx i)⟩

#print axioms example_class
#print axioms almost_all
end
end BCert.Cylinder
