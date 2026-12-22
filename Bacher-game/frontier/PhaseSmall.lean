import PhaseBase
import SeventyScale

/- Check also the additions below the largest fixed pile. -/
namespace BCert.Phase
variable {n d : ℕ}

def Boundary (d : ℕ) : Prop :=
  ∃ b, valid b 0 = true ∧
    ((List.range' 1 (d*24)).all fun x =>
      if d ∣ x then true else
        Seventy.report (fun c => peek b (x::c)) (stem d).sublists (label d x)) = true

set_option maxHeartbeats 0 in
theorem boundary_data : Boundary 2 ∧ Boundary 3 ∧ Boundary 4 := by
  exact ⟨⟨proposed 2 48,by native_decide⟩,⟨proposed 3 72,by native_decide⟩,
    ⟨proposed 4 96,by native_decide⟩⟩

theorem boundary (cert : Boundary d) (hd : 0 < d) (hn : 0 < n) (low : n ≤ d*24)
    (off : ¬d ∣ n) : Good (members [n,d*24,d*4,d*3]) ↔ d=4 ∧ n%1152=3 := by
  obtain ⟨b,hb,H⟩ := cert
  have test := List.all_eq_true.mp H n (memRange hn (by omega))
  rw [if_neg off] at test
  have seed : Good (members (stem d)) :=
    (scaled_members hd (xs:=[24,4,3]) (by decide)).mpr Seventy.seed_good
  have ne : n ∉ stem d := by
    intro h
    simp only [stem,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> exact off (dvd_mul_right _ _)
  obtain ⟨L,law⟩ := exists_game
  have result (c : List ℕ) (z : Bool) (hz : peek b (n::c)=some z) :
      (↑(n::c) : Pos) ∈ L ↔ z=true := by
    unfold peek at hz
    cases e : norm (n::c) with
    | nil => simp [e] at hz
    | cons i t =>
      rw [e] at hz
      exact BCert.sound law hb _ _ _ _ (by rw [←e,norm_ok]) hz
  change Good (members (n::stem d)) ↔ _
  rw [extension_tests law (stem d) (by simp [stem];omega) ne,and_iff_right seed]
  unfold Seventy.report label at test
  split at test
  · rename_i h
    simp only [List.all_eq_true,beq_iff_eq] at test
    exact iff_of_true (fun c hc => (result _ _ (test c hc)).mpr rfl) (of_decide_eq_true h)
  rename_i h
  simp only [List.any_eq_true,beq_iff_eq] at test
  obtain ⟨c,hc,z⟩ := test
  exact iff_of_false (fun all => Bool.noConfusion ((result _ _ z).mp (all c hc)))
    (fun hit => h (decide_eq_true hit))

#print axioms boundary_data
#print axioms boundary
end BCert.Phase
