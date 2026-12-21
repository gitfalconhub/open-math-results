import Dilation

namespace BCert.Uniform

variable {B h d x : ℕ} {s : List ℕ}

def Test (s : List ℕ) (d x : ℕ) := Good (members (x::times d s))

theorem stable (hs : Narrow B s) (height : (↑s : Pos).sum ≤ h)
    (nd : s.Nodup) (hd : 0<d) (hx : d*start B h ≤ x) (k : ℕ) :
    Test s d (x+d*cycle B h*k) ↔ Test s d x :=
  repeatPeriod (P:=Test s d) (fun _ hz => uniform_dilation hs height nd hd hz) x hx k

/-- A single hit in this window certifies arbitrarily large individual
    additions. The same formula for the endpoints works at every scale. -/
theorem unbounded_iff (hs : Narrow B s) (height : (↑s : Pos).sum ≤ h)
    (nd : s.Nodup) (hd : 0<d) :
    (∀ K, ∃ x>K, Test s d x) ↔
      ∃ y, d*start B h ≤ y ∧ y < d*(start B h+cycle B h) ∧ Test s d y := by
  constructor
  · intro inf
    obtain ⟨x,lt,ok⟩ := inf (d*start B h)
    obtain ⟨y,lo,hi,H⟩ := window hs height nd hd lt.le
    exact ⟨y,lo,hi,H.mp ok⟩
  · rintro ⟨y,lo,_,ok⟩ K
    have h₁ : 1≤d*cycle B h := Nat.mul_pos hd (pos_cycle _ _)
    have h₂ := Nat.mul_le_mul_right (K+1) h₁
    exact ⟨_,by rw [Nat.one_mul] at h₂;omega,(stable hs height nd hd lo (K+1)).mpr ok⟩

/-- Failure of the one-window test stops every infinite good set through
    the scaled seed, including supersets with unscaled other members. -/
theorem bounded (hs : Narrow B s) (height : (↑s : Pos).sum ≤ h)
    (nd : s.Nodup) (hd : 0<d)
    (empty : ∀ y, d*start B h ≤ y → y < d*(start B h+cycle B h) → ¬Test s d y)
    {S : Set ℕ} (good : Good S) (contains : members (times d s) ⊆ S) :
    S ⊆ {x | x < d*start B h} := by
  refine window_obstruction (times d s) _ (d*cycle B h)
    (Nat.mul_pos hd (pos_cycle B h)) (fun _ hx => uniform_dilation hs height nd hd hx)
    (fun y lo hi => empty y lo (by rwa [Nat.mul_add])) S good contains

#print axioms stable
#print axioms unbounded_iff
#print axioms bounded
end BCert.Uniform
