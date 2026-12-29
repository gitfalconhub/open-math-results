import SweepCount

namespace BCert.Sweep
open Finset
open scoped Classical
noncomputable section

/-- Use the same number for the tested length and the accuracy parameter. -/
def depth (D R H M : ℕ) := D*R*M+(D*M+1)*H+1

theorem absorb {D R H M n z : ℕ} (pos : 0 < D) (rate : 0 < R)
    (A : ℕ) (size : A = depth D R H M)
    (cmp : A*n*(R*A) ≤ D*(A+1)*(A*z) + A*n*H) :
    R*M*n ≤ (D*M+1)*z := by
  have ha : D*R*M + (D*M+1)*H < A := by rw [size,depth];omega
  have guard : D*(A+1)*(R*M)+(D*M+1)*H ≤ (D*M+1)*(R*A) := by
    have q := ha.le.trans (Nat.le_mul_of_pos_left A rate)
    ring_nf at q ⊢
    omega
  have result := Nat.mul_le_mul_left (D*M+1) cmp
  have want := Nat.mul_le_mul_right (A*n) guard
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos pos (show 0 < A+1 by omega))
    (show 0 < A by omega))
  ring_nf at result want ⊢
  omega

variable {α β σ : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
variable {n D R H M : ℕ} {T : Rule α σ}

theorem rate (bal : T.Balance D R H) (pos : 0 < D) (rate : 0 < R)
    (start : β → σ) (tag : ℕ → β) (marks : ℕ → α) (c : ℕ → ℕ)
    (freq : Frequent (depth D R H M) (depth D R H M) n tag marks)
    (safe : ∀ i, i+depth D R H M≤n →
      T.bill (start (tag i)) (fun j : Fin (depth D R H M) => marks (i+j.val)) ≤
        ∑ j ∈ range (depth D R H M), c (i+j)) :
    R*M*n ≤ (D*M+1)*(∑ i ∈ range n,c i) :=
  absorb pos rate _ rfl (Rule.amount bal start tag marks c freq safe)

omit [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] in
/-- A local lower-bound certificate. At each reset the initial credit is zero. -/
theorem budget {m : ℕ} (tag : ℕ → β) (marks : ℕ → α) (c : ℕ → ℕ)
    (start : β → σ) (credit : σ → ℕ → ℕ) (ok : σ → ℕ → Prop)
    (init : ∀ i, i≤n → ok (start (tag i)) i ∧ credit (start (tag i)) i=0)
    (step : ∀ i, i<n → ∀ s, ok s i →
      let p := T.turn s (marks i)
      ok p.1 (i+1) ∧ p.2 + credit p.1 (i+1) ≤ credit s i + c i)
    (i : ℕ) (fit : i+m≤n) :
    T.bill (start (tag i)) (fun j : Fin m => marks (i+j.val)) ≤
      ∑ j ∈ range m, c (i+j) := by
  have scan (m i : ℕ) (fit : i+m≤n) (s : σ) (good : ok s i) :
      T.bill s (fun j : Fin m => marks (i+j.val)) ≤
        credit s i + ∑ j ∈ range m, c (i+j) := by
    induction m generalizing i s with
    | zero => simp [Rule.bill]
    | succ m ih =>
      obtain ⟨yes,paid⟩ := step i (by omega) s good
      have rest :=  ih (i+1) (by omega) _ yes
      rw [Rule.bill,sum_range_succ']
      rw [show Fin.tail (α:=fun _ : Fin (m+1) => α) (fun j => marks (i+j.val)) =
        (fun j : Fin m => marks (i+1+j.val)) by funext j; simp [Fin.tail,← Nat.add_assoc,Nat.add_right_comm]]
      simp only [Fin.val_zero,Nat.add_zero]
      rw [show (∑ j ∈ range m, c (i+(j+1))) = ∑ j ∈ range m, c (i+1+j) by
        apply sum_congr rfl;intro j _;congr 1;omega]
      omega
  obtain ⟨ready,free⟩ := init i (by omega)
  simpa only [free,zero_add] using scan m i fit _ ready

#print axioms rate
#print axioms budget
end
end BCert.Sweep
