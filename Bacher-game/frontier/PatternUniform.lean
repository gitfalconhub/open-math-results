import PatternExact

/- Aggregate optimal periods of individual rows. Restricting the
   universe to 1 through h requires only the rows contained in it. -/
namespace BCert.Single.Sixteen

def totals : List Pattern → ℕ × ℕ
  | [] => (1,1)
  | e::es =>
    let v := totals es
    (max e.start v.1, Nat.lcm e.period v.2)

def selected (h : ℕ) : List Pattern :=
  patterns.filter fun e => e.seed.all fun x => decide (x ≤ h)

/-- A single shift working for every starting set contained in 1 through h. -/
def Common (h a p : ℕ) : Prop :=
  ∀ T : Set ℕ, (∀ x ∈ T, 0 < x ∧ x ≤ h) → Period T a p

def optimum : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | 1 => (1,2)
  | 2 => (1,4)
  | 3 => (1,12)
  | 4 => (1,24)
  | 5 => (14,120)
  | 6 => (14,120)
  | 7 => (14,840)
  | 8 => (14,1680)
  | 9 => (60,5040)
  | 10 => (65,5040)
  | 11 => (65,221760)
  | 12 => (65,221760)
  | 13 => (86,2882880)
  | 14 => (86,2882880)
  | 15 => (86,2882880)
  | 16 => (609,2882880)
  | _ => (0,0)

theorem totals_iff {a p : ℕ} (ha : 0 < a) (ps : List Pattern) :
    ((totals ps).1 ≤ a ∧ (totals ps).2 ∣ p) ↔ ∀ e ∈ ps, e.start ≤ a ∧ e.period ∣ p := by
  induction ps with
  | nil => simp [totals,show 1 ≤ a from ha]
  | cons e es ih =>
    simp only [totals,max_le_iff,Nat.lcm_dvd_iff,List.forall_mem_cons,←ih]
    tauto

theorem calculated : ∀ h ∈ List.range 17, totals (selected h)=optimum h := by
  native_decide

theorem uniform {h a p : ℕ} (le : h ≤ 16) (ha : 0 < a) (hp : 0 < p) :
    Common h a p ↔ (optimum h).1 ≤ a ∧ (optimum h).2 ∣ p := by
  rw [←calculated h (List.mem_range.mpr (by omega)),totals_iff ha]
  constructor
  · intro all e m
    obtain ⟨mem,lo⟩ := List.mem_filter.mp m
    apply (period_iff mem ha hp).mp
    have w := ((all_seeds _).mpr ⟨e.seed,(row mem).1,rfl⟩).2
    refine all _ (fun x hx => ⟨(w x hx).1,?_⟩)
    exact of_decide_eq_true (List.all_eq_true.mp lo x hx)
  intro every T hT
  by_cases good : Good T
  · have w : Within T := fun x m => ⟨(hT x m).1,(hT x m).2.trans le⟩
    obtain ⟨e,m,rfl⟩ := exists_row good w
    refine (period_iff m ha hp).mpr (every e (List.mem_filter.mpr ⟨m,?_⟩))
    exact List.all_eq_true.mpr (fun x hx => decide_eq_true (hT _ hx).2)
  have none (n : ℕ) : ¬ChoiceAt T n :=
    fun v => good (subset_good v.2.2 (Set.subset_insert _ _))
  exact fun n _ => iff_of_false (none _) (none _)

theorem sixteen {a p : ℕ} (ha : 0 < a) (hp : 0 < p) :
    Common 16 a p ↔ 609 ≤ a ∧ 2882880 ∣ p := uniform (by decide) ha hp

#print axioms totals_iff
#print axioms calculated
#print axioms uniform
#print axioms sixteen
end BCert.Single.Sixteen
