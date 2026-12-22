import JointData
import PackedSound
import SeventyScale

/- From a checked row to the simultaneous-addition and exclusion tests.
   The numerical checks enter separately. -/
namespace BCert.Seventy
open Packed
variable {L : Set Pos} {g : Grid} {i j x y n : ℕ}

theorem at_bit (law : IsPSet L) (table : validGrid g n = true)
    (px : 0 < x) (le : x ≤ n) {c : List ℕ} {v : Bool}
    (hv : bit g n c x = some v) : (↑(x::c) : Pos) ∈ L ↔ v=true := by
  unfold bit at hv
  cases h : reader g n c with
  | none => simp [h] at hv
  | some z =>
    simp only [h,Option.map_some,Option.some.injEq] at hv
    rw [←hv]
    exact Packed.sound law table _ _ _ _ rfl px le h

private theorem together (law : IsPSet L) (hx : 24 < x) (gt : x < y)
    (gx : Good (members (x::seed))) (gy : Good (members (y::seed))) :
    Good (members (y::x::seed)) ↔
      ∀ c ∈ seed.sublists, (↑(y::x::c) : Pos) ∈ L := by
  have h := ((extension_tests law seed (by decide) (x:=y) (by simp [seed];omega)).mp gy).2
  rw [extension_tests law (x::seed) (by simp [seed];omega) (by simp [seed];omega),
    and_iff_right gx]
  constructor
  · intro k c hc
    exact k _ (List.mem_sublists.mpr ((List.mem_sublists.mp hc).cons_cons x))
  intro f c hc
  cases List.mem_sublists.mp hc with
  | cons _ sub => exact h _ (List.mem_sublists.mpr sub)
  | cons_cons _ sub => exact f _ (List.mem_sublists.mpr sub)

/-- All eight simultaneous tests are required on top of both individual hits. -/
theorem checked_pair (cert : pairCheck g 3360 70 = true)
    (pi : 0 < i) (lt : i < j) (hi : j ≤ 70) :
    Good (members [48*j,48*i,24,4,3]) ↔ (i,j) ∈ pairs := by
  obtain ⟨L,law⟩ := exists_game
  have a : Good (members [48*i,24,4,3]) := (exact_four (by omega)).mpr (by omega)
  have b : Good (members [48*j,24,4,3]) := (exact_four (by omega)).mpr (by omega)
  simp only [pairCheck,Bool.and_eq_true] at cert
  have line := scan_ok cert.2 (by omega : 0 < j) hi
  have test := scan_ok line pi (by omega)
  change Good (members (48*j::48*i::seed)) ↔ _
  rw [together law (by omega) (by omega) a b]
  by_cases hit : (i,j) ∈ pairs
  · simp only [verifyPair,report,hit,decide_true,if_true,List.all_eq_true,beq_iff_eq] at test
    exact iff_of_true (fun c hc => (at_bit law cert.1 (by omega : 0 < 48*j)
      (by omega) (test c hc)).mpr rfl) hit
  simp only [verifyPair,report,hit,decide_false,Bool.false_eq_true,if_false,
    List.any_eq_true,beq_iff_eq] at test
  obtain ⟨c,hc,e⟩ := test
  exact iff_of_false (fun all => Bool.noConfusion
    ((at_bit law cert.1 (by omega : 0 < 48*j) (by omega) e).mp (all c hc))) hit

theorem veto {d : ℕ} {a : List ℕ} {ts : List (ℕ × ℕ)}
    (cert : misses g n d a ts = true) (entry : (i,j) ∈ ts)
    (nd : (d*j::d*i::a).Nodup) : ¬Good (members (d*j::d*i::a)) := by
  obtain ⟨L,law⟩ := exists_game
  simp only [misses,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at cert
  obtain ⟨⟨p,q⟩,e⟩ := cert.2 _ entry
  intro good
  have h := needed good nd (List.Sublist.refl _) (by simp) L law
  exact Bool.noConfusion ((at_bit law cert.1 p q e).mp h)

#print axioms at_bit
#print axioms checked_pair
#print axioms veto
end BCert.Seventy
