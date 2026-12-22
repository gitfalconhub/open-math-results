import PairedMiss

namespace BCert.PairedMiss
open EvenRay
variable {L : Set Pos} {a b z N : ℕ}

/-- The two odd arguments differ by b-3a when b ≥ 3a. We subtract last,
    so the condition also works for 2a < b < 3a. -/
def Covered (L : Set Pos) (a b N : ℕ) : Prop :=
  ∀ n ≥ N, n%2=1 → triple L a (b-2*a) n ∨ triple L a (b-2*a) (n+b-3*a)

/-- Every interval of length 2b starting at or after the seed contains
    an odd hit. The required coverage starts at the first prospective
    continuation, which can be strictly later than the seed. -/
theorem bounded_gaps (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (hb : 2*a < b)
    (cover : Covered L a b N) (start : N ≤ z+b+a) (odd : z%2=1)
    (hit : triple L a b z) :
    ∀ n ≥ z, ∃ y, n ≤ y ∧ y < n+2*b ∧ y%2=1 ∧ triple L a b y := by
  have grow (x : ℕ) (lx : z ≤ x) (ox : x%2=1) (v : triple L a b x) :
      ∃ y, x < y ∧ y ≤ x+2*b ∧ y%2=1 ∧ triple L a b y := by
    have c := cover (x+b+a) (by omega) (by omega)
    rw [show x+b+a+b-3*a=x+2*b-2*a by omega] at c
    rcases step law (by omega) hb (by omega) v c with early | late
    · exact ⟨x+b+a,by omega,by omega,by omega,early⟩
    exact ⟨x+2*b,by omega,by omega,by omega,late⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact ⟨z,le_rfl,by omega,odd,hit⟩
  | succ n hn ih =>
    obtain ⟨y,lo,hi,oy,v⟩ := ih
    rcases lt_or_eq_of_le lo with lt | rfl
    · exact ⟨y,by omega,by omega,oy,v⟩
    obtain ⟨w,lw,hw,ow,h⟩ := grow _ hn oy v
    exact ⟨w,by omega,by omega,ow,h⟩

theorem unbounded (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (hb : 2*a < b)
    (cover : Covered L a b N) (start : N ≤ z+b+a) (odd : z%2=1)
    (hit : triple L a b z) :
    ∀ B, ∃ y > B, y%2=1 ∧ triple L a b y := by
  intro B
  obtain ⟨y,lo,_,oy,v⟩ := bounded_gaps law oa ob hb cover start odd hit (z+B+1) (by omega)
  exact ⟨y,by omega,oy,v⟩

#print axioms bounded_gaps
#print axioms unbounded
end BCert.PairedMiss
