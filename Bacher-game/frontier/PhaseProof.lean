import PhaseBase
import SeventyScale

namespace BCert.Phase
open PartialCycle
variable {d n p : ℕ}

private theorem from_test {L : Set Pos} {x : ℕ} {f : List ℕ → Option Bool}
    (judge : test d f x = true) (off : ¬d ∣ x)
    (whole : label d x = true → (↑(n::stem d) : Pos) ∈ L)
    (results : ∀ c v, f c = some v → ((↑(n::c) : Pos) ∈ L ↔ v=true)) :
    (∀ c ∈ (stem d).sublists, (↑(n::c) : Pos) ∈ L) ↔ label d x=true := by
  unfold test at judge
  rw [if_neg off] at judge
  unfold Seventy.report at judge
  split at judge
  · rename_i h
    simp only [List.all_eq_true,beq_iff_eq] at judge
    refine iff_of_true ?_ h
    intro c hc
    have v := judge c hc
    unfold supplement at v
    split at v
    · rename_i k
      rw [k.2]
      exact whole h
    exact (results _ _ v).mpr rfl
  rename_i h
  simp only [List.any_eq_true,beq_iff_eq] at judge
  obtain ⟨c,hc,z⟩ := judge
  unfold supplement at z
  rw [if_neg (fun e => h e.1)] at z
  exact iff_of_false (fun all => Bool.noConfusion ((results _ _ z).mp (all c hc))) h

theorem off_rule (ready : Ready d)
    (whole : ∀ L : Set Pos, IsPSet L → d=4 → n%1152=3 → (↑(n::stem d) : Pos) ∈ L) (high : d*24 < n) (off : ¬d ∣ n) :
    Good (members [n,d*24,d*4,d*3]) ↔ d=4 ∧ n%1152=3 := by
  obtain ⟨a,p,b,g,h⟩ := ready
  simp only [completed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hd,A,dp,m⟩,v⟩,ok⟩,lo⟩,hi⟩ := h
  have seed : Good (members (stem d)) :=
    (scaled_members hd (xs:=[24,4,3]) (by decide)).mpr Seventy.seed_good
  obtain ⟨L,law⟩ := exists_game
  change Good (members (n::stem d)) ↔ _
  rw [extension_tests law (stem d) (by simp [stem];omega) (by simp [stem];omega),
    and_iff_right seed]
  by_cases early : n < a
  · have trial := lo n (memRange high (by omega))
    have e := from_test (n:=n) (L:=L) trial off
      (fun h => by
        simp only [label,decide_eq_true_eq] at h
        exact whole L law h.1 h.2)
      (fun c z hz => BCert.sound law v _ n c z rfl hz)
    simpa only [label,decide_eq_true_eq] using e
  have ppos : 0 < p := by
    have op := ok
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at op
    exact op.1.2
  have trial := hi (n%p) (List.mem_range.mpr (Nat.mod_lt n ppos))
  have outside : ¬ d ∣ n%p := by
    intro e
    have hx := Nat.dvd_add e (dvd_mul_of_dvd_left dp (n/p))
    rw [Nat.mod_add_div] at hx
    exact off hx
  have answer (c : List ℕ) (z : Bool) (hz : lookup g p c (n%p)=some z) :
      (↑(n::c) : Pos) ∈ L ↔ z=true := by
    apply PartialCycle.sound law v ok _ n c z rfl (by omega)
    simpa only [lookup,value,Nat.mod_mod] using hz
  have core : label d (n%p)=true → (↑(n::stem d) : Pos) ∈ L := by
    simp only [label,decide_eq_true_eq]
    rintro ⟨h,t⟩
    rw [Nat.mod_mod_of_dvd n (m h)] at t
    exact whole L law h t
  rw [from_test trial outside core answer,label,decide_eq_true_eq]
  by_cases h4 : d=4
  · rw [Nat.mod_mod_of_dvd n (m h4)]
  simp [h4]

#print axioms off_rule
end BCert.Phase
