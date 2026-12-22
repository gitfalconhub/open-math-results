import PatternTable
import SixteenAll

/- The machine-checked table specifies the addition predicate and its
   two optimal parameters. Each row represents the original game. -/
namespace BCert.Single

namespace Pattern

theorem repeats_of_dvd {e : Pattern} (opt : e.Optimal) {a p : ℕ}
    (h : e.start ≤ a) (div : e.period ∣ p) : Repeats e.seed a p := by
  obtain ⟨q,rfl⟩ := div
  intro n hn
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.trans (opt.2.2.1 _ (by omega))

end Pattern

namespace Sixteen
variable {T : Set ℕ} {e : Pattern}

theorem row (m : e ∈ patterns) :
    e.seed ∈ seeds ∧ e.Exact ∧ e.Optimal := by
  obtain ⟨b,v,ok⟩ := table
  have q := List.all_eq_true.mp ok e m
  simp only [entryOK,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨⟨mem,sharp⟩,ready⟩ := q
  have h := Pattern.exact_of_check v (listed mem).1 ready
  exact ⟨mem,h,Pattern.minimal h sharp⟩

def Period (S : Set ℕ) (a p : ℕ) : Prop :=
  ∀ n ≥ a, ChoiceAt S n ↔ ChoiceAt S (n+p)

theorem period_iff {a p : ℕ} (m : e ∈ patterns) (ha : 0 < a) (hp : 0 < p) :
    Period (members e.seed) a p ↔ e.start ≤ a ∧ e.period ∣ p := by
  have opt := (row m).2.2
  simp only [Period,choices]
  exact ⟨opt.2.2.2 a p ha hp,fun h => Pattern.repeats_of_dvd opt h.1 h.2⟩

theorem exists_row (g : Good T) (h : Within T) :
    ∃ e ∈ patterns, T=members e.seed := by
  obtain ⟨s,m,rfl⟩ := (all_seeds T).mp ⟨g,h⟩
  obtain ⟨e,hit,rfl⟩ := List.mem_map.mp (all_rows.2.2.1 s m)
  exact ⟨e,hit,rfl⟩

/-- Exact admission and the complete set of valid threshold-period pairs. -/
theorem exact_table (g : Good T) (h : Within T) :
    ∃ e ∈ patterns, T=members e.seed ∧
      (∀ n : ℕ, 0 < n → (ChoiceAt T n ↔ e.predicts n=true)) ∧
      ∀ a p : ℕ, 0 < a → 0 < p → (Period T a p ↔ e.start ≤ a ∧ e.period ∣ p) := by
  obtain ⟨e,m,rfl⟩ := exists_row g h
  exact ⟨e,m,rfl,fun n hn => choices.trans ((row m).2.1 n hn),
    fun _ _ ha hp => period_iff m ha hp⟩

#print axioms Pattern.repeats_of_dvd
#print axioms row
#print axioms period_iff
#print axioms exact_table
end Sixteen
end BCert.Single
