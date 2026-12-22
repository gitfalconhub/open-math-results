import SingleBook

/- A finite list can certify completeness without enumerating the full
   power set. Removing the largest member of a good set leaves a good set. -/
namespace BCert.Single

variable {B n : ℕ} {b : Book} {s t : List ℕ} {R : List (List ℕ)}

def frontier (b : Book) (R : List (List ℕ)) (n : ℕ) : Bool :=
  decide ([] ∈ R) && (R.all fun t => (List.range' 1 n).all fun x =>
    if t.all (fun y => decide (y < x)) then
      decide (x::t ∈ R) || test b (x::t) false
    else true)

theorem subset_good {S U : Set ℕ} (good : Good S) (inc : U ⊆ S) : Good U :=
  fun L law V ne sub => good L law V ne (sub.trans inc)

theorem subset_many (many : Unbounded s) (inc : members t ⊆ members s) :
    Unbounded t := by
  intro N
  obtain ⟨x,lt,px,out,g⟩ := many N
  refine ⟨x,lt,px,fun hx => out (inc hx),subset_good g ?_⟩
  intro v hv
  exact List.mem_cons.mpr ((List.mem_cons.mp hv).imp_right (fun h => inc h))

theorem covers (v : valid b B = true) (all : frontier b R n = true)
    (desc : s.Pairwise (· > ·)) (bd : ∀ x ∈ s, 0 < x ∧ x ≤ n) (good : Good (members s)) :
    s ∈ R := by
  simp only [frontier,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at all
  induction s with
  | nil => exact all.1
  | cons x s ih =>
    obtain ⟨lt,order⟩ := List.pairwise_cons.mp desc
    have sub : members s ⊆ members (x::s) := fun _ h => List.mem_cons.mpr (Or.inr h)
    have tail := ih order (fun j h => bd j (sub h)) (subset_good good sub)
    have hx := bd x List.mem_cons_self
    have q := all.2 s tail x (memRange hx.1 (by omega))
    rw [if_pos lt,Bool.or_eq_true,decide_eq_true_eq] at q
    apply q.resolve_right
    intro h
    have nd : (x::s).Nodup := desc.imp (fun k => ne_of_gt k)
    exact Bool.noConfusion ((correct v nd h).mp good)

#print axioms subset_many
#print axioms covers
end BCert.Single
