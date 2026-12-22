import RayProjection

namespace BCert.RayProjection
open PairWindow (pair)
variable {L : Set Pos} {a b u p x M : ℕ}

def Cycle (L : Set Pos) (a b p : ℕ) :=
  ∃ M : ℕ, ∀ x ≥ M, Hit L a b (x+p) ↔ Hit L a b x

def Symmetry (L : Set Pos) (a b p : ℕ) :=
  ∀ u, Window a b u → (Column L a b (u+p) ↔ Column L a b u)

theorem iterate (rule : ∀ x ≥ M, Hit L a b (x+p) ↔ Hit L a b x)
    (hi : M ≤ x) (k : ℕ) : Hit L a b (x+p*k) ↔ Hit L a b x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,rule _ (by omega),ih]

/-- A nonempty repeating list necessarily feels the larger pile b.
    On an even column use the passing residue 0. On an odd column
    use the failing residue b and shift by b to reverse the outcome. -/
theorem large_divides (law : IsPSet L) (h : Ray a b) (w : Window a b u)
    (c : Column L a b u) (cyc : Cycle L a b p) : b ∣ p := by
  have ha := h.ha
  have lt := h.lt
  have odd := h.odd
  obtain ⟨M,rule⟩ := cyc
  let v := if u%2=0 then 2*b else b
  let z := if u%2=0 then 0 else b
  have par : u%2=v%2 := by unfold v;split <;> omega
  have add : v+z=2*b := by unfold v z;split <;> omega
  have off : z=0 ∨ z=b := by unfold z;split <;> simp
  obtain ⟨x,hi,ex,ey⟩ := lift (by omega) (by omega) h.cop par (M+start a b)
  have dv : 2*b ∣ x+z := ((ey.add_right z).dvd_iff (dvd_refl _)).mpr (by rw [add])
  have base : pair (x+z) b ∈ L := by
    have e := dv.modEq_zero_nat.trans (dvd_refl (2*b)).modEq_zero_nat.symm
    rw [PairWindow.pair_same law (by omega) (by omega) (by omega) e,PairWindow.swap]
    exact (PairWindow.scaled_pair law (by omega : 0<b) (by decide : 0<2)).mpr rfl
  let m := 2*a*p
  have column (k : ℕ) : Column L a b (x+m*k) := by
    have e : x+m*k ≡ x [MOD 2*a] := by
      unfold m
      change (x+2*a*p*k)%(2*a)=x%(2*a)
      rw [Nat.mul_assoc (2*a),Nat.add_mul_mod_self_left]
    exact (same law h (by omega) w.1 (e.trans ex)).mpr c
  have init : Column L a b x := by simpa using column 0
  have move (k : ℕ) : pair (x+m*k) b ∈ L ↔ pair x b ∈ L := by
    have q := iterate rule (by omega : M ≤ x) (2*a*k)
    rw [show p*(2*a*k)=m*k by unfold m;ring] at q
    simpa only [Hit,and_iff_right (column k),and_iff_right init] using q
  have tests (k : ℕ) : PairWindow.PairAdd L {b} (x+z+m*k) := by
    intro y hy
    rw [Finset.mem_singleton] at hy
    subst y
    rw [Nat.add_right_comm x z]
    rcases off with e|e
    · rw [e,Nat.add_zero] at base ⊢
      exact (move k).mpr base
    rw [e,PairWindow.subtract law _ _ (by omega) (by omega)] at base ⊢
    exact (not_congr (move k)).mpr base
  have d : 2*b ∣ 2*a*p :=
    PairWindow.aligned law (S:={b}) (by simp;omega) (by omega : 0<x+z)
      (by simpa using dv) tests b (by simp)
  rw [Nat.mul_assoc] at d
  exact h.cop.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp d)

#print axioms iterate
#print axioms large_divides
end BCert.RayProjection
