import OddGood

/- A successful aligned input rules out every proper shortening of the
   6d period by the existing progression reflection lemma. -/
namespace BCert.OddGood
open PairWindow (pair)
variable {L : Set Pos} {k d J u : ℕ}

theorem least_from_aligned (law : IsPSet L) (hk : 0<k) (hd : d%6=4)
    (bound : d≤J) (step : ∀ n>J, Pass k d (n+6*d) ↔ Pass k d n)
    (hu : J<u) (aligned : 6*d ∣ u) (ok : Pass k d u) (p : ℕ) :
    (∃ N, ∀ n≥N, Pass k d (n+p) ↔ Pass k d n) ↔ 6*d ∣ p := by
  have iterate (x : ℕ) (hx : J<x) (i : ℕ) : Pass k d (x+6*d*i) ↔ Pass k d x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,step _ (by omega)]
      exact ih
  constructor
  · rintro ⟨N,per⟩
    let x := u+6*d*N
    have high : d<x ∧ N≤x := by
      have := Nat.le_mul_of_pos_left N (by omega : 0<6*d)
      unfold x
      omega
    have yes : Pass k d x := (iterate u hu N).mpr ok
    have roll (j : ℕ) : Pass k d (x+p*j) := by
      induction j with
      | zero => simpa using yes
      | succ j ih =>
        rw [Nat.mul_succ,←Nat.add_assoc,per _ (by omega)]
        exact ih
    have div : 6*d ∣ x := Nat.dvd_add aligned (dvd_mul_right _ _)
    have all : ∀ a ∈ ({3,d} : Finset ℕ), 2*a ∣ p := by
      refine PairWindow.aligned law (S:={3,d}) (x:=x) (by simp;omega) (by omega) ?_ ?_
      · intro a ha
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with h|h <;> subst a
        · exact dvd_trans (dvd_mul_right 6 d) div
        exact dvd_trans (show 2*d ∣ 6*d from ⟨3,by omega⟩) div
      · intro j a ha
        have w := (pass_iff law hk hd (by omega : d<x+p*j)).mp (roll j)
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with h|h <;> subst a
        · exact w.2.1
        exact w.1
    have h6 : 6 ∣ p := all 3 (by simp)
    have h2d : 2*d ∣ p := all d (by simp)
    have cop : Nat.Coprime 3 (2*d) := by
      change Nat.gcd 3 (2*d)=1
      rw [Nat.gcd_rec,show 2*d%3=2 by omega]
      decide
    rw [show 6*d=3*(2*d) by omega]
    exact cop.mul_dvd_of_dvd_of_dvd (dvd_trans (by decide : 3 ∣ 6) h6) h2d
  · rintro ⟨i,rfl⟩
    exact ⟨J+1,fun n hn => iterate n hn i⟩

theorem sharp (law : IsPSet L) (hk : 0<k) (hd : d%6=4) (bound : d≤J)
    (prev : OddRow.FromOdd L 3 (d-3) J) (hu : J<u) (aligned : 6*d ∣ u)
    (ok : Pass k d u) (p : ℕ) :
    (∃ N, ∀ n≥N, Pass k d (n+p) ↔ Pass k d n) ↔ 6*d ∣ p :=
  least_from_aligned law hk hd bound
    (fun _ hn => period law hk hd bound (OddRow.bridge_three law hd bound prev) hn)
    hu aligned ok p

#print axioms least_from_aligned
#print axioms sharp
end BCert.OddGood
