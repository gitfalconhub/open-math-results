import PhaseProof
import PhaseCheck
import PhaseSmall
import StrideTest

namespace BCert.Phase
variable {d n m : ℕ}

def Pass (d n : ℕ) : Prop := Good (members [n,d*24,d*4,d*3])

def Many (d : ℕ) : Prop := ∀ b : ℕ, ∃ n > b, Pass d n

theorem grid_rule (hd : 0 < d) (hm : 0 < m) :
    Pass d (d*m) ↔ Seventy.Allowed m := by
  have seed : Good (members [d*24,d*4,d*3]) :=
    (scaled_members hd (xs:=[24,4,3]) (by decide)).mpr Seventy.seed_good
  by_cases named : m=3 ∨ m=4 ∨ m=24
  · apply iff_of_true _ (by unfold Seventy.Allowed;tauto)
    have sub : members [d*m,d*24,d*4,d*3] ⊆ members [d*24,d*4,d*3] := by
      intro t ht
      simp [members] at ht ⊢
      rcases named with rfl | rfl | rfl <;> tauto
    exact fun L law u e h => seed L law u e (h.trans sub)
  exact (scaled_members hd (xs:=[m,24,4,3]) (by simp;omega)).trans (Seventy.classify hm)

/-- No restriction on the size of the prospective new heap. -/
theorem classify (hd : 0 < d) (le : d ≤ 4) (hn : 0 < n) :
    Pass d n ↔ (∃ m, n=d*m ∧ Seventy.Allowed m) ∨ (d=4 ∧ n%1152=3) := by
  by_cases grid : d ∣ n
  · obtain ⟨m,rfl⟩ := grid
    have hm : 0 < m := Nat.pos_of_ne_zero (fun e => by simp [e] at hn)
    rw [grid_rule hd hm]
    constructor
    · exact fun h => Or.inl ⟨m,rfl,h⟩
    rintro (⟨v,e,h⟩|⟨rfl,h⟩)
    · exact (Nat.mul_left_cancel hd e).symm ▸ h
    omega
  have c : d=2 ∨ d=3 ∨ d=4 := by
    have h : d≠1 := fun e => grid (by rw [e]; exact one_dvd _)
    omega
  have no : ¬∃ m, n=d*m ∧ Seventy.Allowed m := by
    rintro ⟨m,eq,_⟩
    exact grid ⟨m,eq⟩
  rw [or_iff_right no]
  by_cases hi : d*24 < n
  · have ready : Ready d := by
      rcases c with rfl|rfl|rfl
      · exact ready2
      · exact ready3
      exact ready4
    apply off_rule ready _ hi grid
    rintro L law rfl hi'
    exact long_hit law hi hi'
  have cert : Boundary d := by
    rcases c with rfl|rfl|rfl
    · exact boundary_data.1
    · exact boundary_data.2.1
    exact boundary_data.2.2
  exact boundary cert hd hn (by omega) grid

theorem exact_first (hd : 0 < d) (le : d ≤ 4) (hi : d*24 < n) :
    Pass d n ↔ (48*d ∣ n ∧ n ≤ 3360*d) ∨ (d=4 ∧ n%1152=3) := by
  rw [classify hd le (by omega)]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨m,rfl,h⟩
    have big : 24 < m := Nat.lt_of_mul_lt_mul_left hi
    unfold Seventy.Allowed at h
    rw [Nat.mul_comm 48,Nat.mul_dvd_mul_iff_left hd,Nat.mul_comm 3360]
    exact ⟨Nat.dvd_of_mod_eq_zero (by omega),Nat.mul_le_mul_left d (by omega)⟩
  rintro ⟨⟨m,h⟩,bound⟩
  rw [Nat.mul_comm 48 d,Nat.mul_assoc] at h
  rw [h,Nat.mul_comm 3360] at bound
  exact ⟨48*m,h,Or.inr (Or.inr (Or.inr
    ⟨Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _),Nat.le_of_mul_le_mul_left bound hd⟩))⟩

theorem least : ∀ d : ℕ, 0 < d → d ≤ 4 → (Many d ↔ d=4) := by
  intro d hd le
  constructor
  · intro many
    obtain ⟨n,lo,m⟩ := many (3360*d)
    rcases (exact_first hd le (by omega : d*24 < n)).mp m with a|b
    · omega
    exact b.1
  rintro rfl b
  refine ⟨1152*(b+1)+3,by omega,?_⟩
  exact (exact_first (d:=4) (by decide) (by decide) (by omega)).mpr (by omega)

theorem scale_many {h : ℕ} (ph : 0 < h) (pd : 0 < d) (m : Many d) : Many (h*d) := by
  intro b
  obtain ⟨n,hi,good⟩ := m (b+d*24)
  have low : n ≤ h*n := by simpa using Nat.mul_le_mul_right n ph
  have hs := (scaled_members ph (xs:=[n,d*24,d*4,d*3]) (by simp;omega)).mpr good
  refine ⟨h*n,by omega,?_⟩
  simpa only [Pass,List.map_cons,List.map_nil,Nat.mul_assoc] using hs

theorem four_family {h : ℕ} (ph : 0 < h) : Many (h*4) :=
  scale_many ph (by decide) ((least 4 (by decide) (by decide)).mpr rfl)

#print axioms grid_rule
#print axioms classify
#print axioms exact_first
#print axioms least
#print axioms scale_many
#print axioms four_family
end BCert.Phase
