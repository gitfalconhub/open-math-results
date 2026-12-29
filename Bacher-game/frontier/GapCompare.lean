import GapCollision

namespace BCert.GapCut
open Window Window.Runs Classical
noncomputable section

/-! Read an ordinary word on one parity of a physical row.
A rise and a drop use different positions of the gap count.
No phase or periodicity is needed for this comparison. -/

def sample (f : Word) (x a : Nat) := f (x + 2*a)

variable {f h : ArrayWord} {x r : Nat}

theorem edge (law : Recurs f h) (hr : 2 ≤ r) (hx : 2*r < x) :
    bit (¬(f r (x+1) ↔ f r (x+3))) ≤
      bit (gap (f r) x) + bit (gap (f r) (x+1)) := by
  by_cases z : f r (x+1)
  · by_cases v : f r (x+3)
    · simp [bit,z,v]
    have g : gap (f r) (x+1) :=
      .inl ⟨z,fun e => adjacent law hr (by omega) e z,v⟩
    simp [bit,z,v,g]
  by_cases v : f r (x+3)
  · have g : gap (f r) x := gap_iff.mpr ⟨z,adjacent law hr (by omega) v,.inr v⟩
    simp [bit,z,v,g]
  simp [bit,z,v]

theorem partial_count (law : Recurs f h) (hr : 2 ≤ r) (hx : 2*r < x)
    (n : Nat) :
    changes (sample (f r) (x+1)) 0 n ≤
      total (fun u => bit (gap (f r) u)) x (2*n) := by
  unfold changes
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have d := edge law hr (show 2*r < x+2*n by omega)
    have eq : delta (sample (f r) (x+1)) n =
        bit (¬(f r (x+2*n+1) ↔ f r (x+2*n+3))) := by
      simp only [delta,sample,bit,show x+1+2*n=x+2*n+1 by omega,
        show x+1+2*(n+1)=x+2*n+3 by omega]
      split <;> rfl
    rw [total,Nat.zero_add,eq,show 2*(n+1)=2*n+1+1 by omega,total,total,
      show x+(2*n+1)=x+2*n+1 by omega]
    omega

theorem compared (law : Recurs f h) (hr : 2 ≤ r) (hx : 2*r < x)
    {n : Nat} (fit : 2*n < r) :
    changes (sample (f r) (x+1)) 0 n ≤ across (f r) r x := by
  have h0 := partial_count law hr hx n
  have hh := Window.mono (c:=fun u => bit (gap (f r) u)) (a:=x)
    (show 2*n ≤ r-1 by omega)
  unfold across
  omega

theorem estimate (law : Recurs f h) (hr : 2 ≤ r) (hx : 2*r < x)
    {n b t : Nat} (top : r = b+t+1) (fit : 2*n < r) (w : Nat) :
    changes (sample (f r) (x+w+1)) 0 n + mass f b r (x+w) t +
      credits f b r x (t+1) w ≤ mass f b r x (t+1) + charges f b r x (t+1) w := by
  have h0 := compared law hr (show 2*r < x+w by omega) fit
  have hh := exact_top f b r x t w top
  omega

#print axioms partial_count
#print axioms compared
#print axioms estimate
end
end BCert.GapCut
