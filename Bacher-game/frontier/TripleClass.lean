import TripleSixteen

namespace BCert.Single.Sixteen

variable {s : List ℕ} {a b c : ℕ}

theorem lookup (ha : 0 < a) (ab : a < b) (bc : b < c) (le : c ≤ 16) :
    Good (members [c,b,a]) ↔ [c,b,a] ∈ names plans :=
  census_iff complete ha ab bc le

theorem result (mem : s ∈ names plans) :
    match kind s with
    | some xs => ExactList s xs
    | none => Unbounded s := by
  obtain ⟨u,m,rfl,_,z⟩ := report complete mem
  rw [← (counts.2.2.2.2.2.2.2 u m).1]
  cases eq : u.goal with
  | last xs => rw [eq] at z; exact z
  | more r => rw [eq] at z; exact z

theorem three : Good (members s3) ∧ ExactList s3 [64,96] := by
  have m : s3 ∈ names plans := by decide
  have a := result m
  rw [show kind s3=some [64,96] by decide] at a
  exact ⟨(lookup (a:=3) (b:=12) (c:=16) (by decide) (by decide) (by decide)
    (by decide)).mpr m,a⟩

theorem five : Good (members s5) ∧ ExactList s5 [160,192] := by
  have m : s5 ∈ names plans := by decide
  have a := result m
  rw [show kind s5=some [160,192] by decide] at a
  exact ⟨(lookup (a:=5) (b:=12) (c:=16) (by decide) (by decide) (by decide)
    (by decide)).mpr m,a⟩

theorem closed_rule (hit : s ∈ closed) : Good (members s) ∧ ∀ n, ¬Extends s n := by
  have table : ∀ t ∈ closed, t ∈ names plans := by decide
  have k := table s hit
  obtain ⟨_,_,_,g,_⟩ := report complete k
  have h := result k
  rw [kind,if_pos hit] at h
  change ExactList s [] at h
  exact ⟨g,fun n t => List.not_mem_nil ((h n).mp t)⟩

/-- Among all triples in the range, precisely two can be enlarged but
    have only bounded choices for an individual new element. -/
theorem finite_nonempty (ha : 0 < a) (ab : a < b) (bc : b < c) (le : c ≤ 16) :
    ((∃ n, Extends [c,b,a] n) ∧ ¬Unbounded [c,b,a]) ↔
      c=16 ∧ b=12 ∧ (a=3 ∨ a=5) := by
  constructor
  · rintro ⟨⟨n,e⟩,bound⟩
    have g : Good (members [c,b,a]) := by
      intro L law U ne sub
      exact e.2.2 L law U ne (fun _ h => List.mem_cons.mpr (Or.inr (sub h)))
    have h := result ((lookup ha ab bc le).mp g)
    by_cases cl : [c,b,a] ∈ closed
    · exact ((closed_rule cl).2 n e).elim
    by_cases t : [c,b,a]=s3
    · simp [s3] at t;tauto
    by_cases z : [c,b,a]=s5
    · simp [s5] at z;tauto
    rw [kind,if_neg cl,if_neg t,if_neg z] at h
    exact (bound h).elim
  rintro ⟨rfl,rfl,rfl|rfl⟩
  · exact ⟨⟨64,(three.2 _).mpr (by decide)⟩, exact_bounded three.2⟩
  exact ⟨⟨160,(five.2 _).mpr (by decide)⟩,exact_bounded five.2⟩

theorem other (ha : 0 < a) (ab : a < b) (bc : b < c) (le : c ≤ 16)
    (g : Good (members [c,b,a])) (out : [c,b,a] ∉ closed)
    (ne3 : [c,b,a] ≠ s3) (ne5 : [c,b,a] ≠ s5) : Unbounded [c,b,a] := by
  have h := result ((lookup ha ab bc le).mp g)
  rw [kind,if_neg out,if_neg ne3,if_neg ne5] at h
  exact h

#print axioms lookup
#print axioms result
#print axioms three
#print axioms five
#print axioms closed_rule
#print axioms finite_nonempty
#print axioms other
end BCert.Single.Sixteen
