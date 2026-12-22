import StrideProof

/- A general test for every index divisible by q above the common
   bound h. The finite table can be proposed by any procedure. -/
namespace BCert.Stride
variable {d r h a p i q : ℕ} {b : Book} {g : Grid} {c : List ℕ} {L : Set Pos}

def matchesAt (g : Grid) (c : List ℕ) (h a p q : ℕ) : Bool :=
  match read g c with
  | none => false
  | some z => (List.range (a+p)).all fun j =>
    if h < j ∧ q ∣ j then z.testBit j else true

def passes (b : Book) (g : Grid) (c : List ℕ) (d r h a p q : ℕ) : Bool :=
  valid b 0 && certified b g d r h a p && decide (q ∣ p) && matchesAt g c h a p q

theorem all_multiples (law : IsPSet L) (ok : passes b g c d r h a p q = true)
    (hi : h < i) (div : q ∣ i) : game d r i c ∈ L := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hb,hg⟩,per⟩,m⟩ := ok
  have bounds := hg
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at bounds
  obtain ⟨j,hj,lo,dv,fit⟩ := representative h a bounds.1.2.2.2 per div hi bounds.1.2.1
  unfold matchesAt at m
  cases hit : read g c with
  | none => simp [hit] at m
  | some z =>
    rw [hit] at m
    have check := List.all_eq_true.mp m j (List.mem_range.mpr hj)
    rw [if_pos ⟨lo,dv⟩] at check
    exact (sound law hb hg _ i j c z rfl fit hit).mpr check

#print axioms all_multiples
end BCert.Stride
