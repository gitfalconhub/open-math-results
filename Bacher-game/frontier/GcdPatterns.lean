import GcdFresh

/-! An exact reduction of the infinite-set question to three
subsequence types, with arbitrarily strong separation on request. -/

namespace BCert.Residues

/-- Build a subsequence satisfying a requirement depending on any earlier index. -/
private theorem choose_far {P : ℕ → Prop} {Q : ℕ → ℕ → Prop}
    (often : ∀ i, ∃ j, i ≤ j ∧ P j)
    (late : ∀ i, ∃ N, ∀ j ≥ N, Q i j) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ i, P (u i)) ∧
      ∀ i j, i < j → Q (u i) (u j) := by
  have all (b : ℕ) : ∃ N, ∀ j ≥ N, ∀ i ≤ b, Q i j := by
    induction b with
    | zero =>
      obtain ⟨N,H⟩ := late 0
      exact ⟨N,fun j hj i hi => by rw [show i=0 by omega];exact H j hj⟩
    | succ b ih =>
      obtain ⟨a,A⟩ := ih
      obtain ⟨c,C⟩ := late (b+1)
      refine ⟨a+c,?_⟩
      intro j hj i hi
      rcases lt_or_eq_of_le hi with lt|eq
      · exact A _ (by omega) i (by omega)
      · rw [eq];exact C j (by omega)
  have step (b : ℕ) : ∃ j, b<j ∧ P j ∧ ∀ i ≤ b, Q i j := by
    obtain ⟨N,H⟩ := all b
    obtain ⟨j,hj,p⟩ := often (N+b+1)
    exact ⟨j,by omega,p,H _ (by omega)⟩
  choose next H using step
  let u : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (next 0) (fun _ t => next t)
  have inc : StrictMono u := strictMono_nat_of_lt_succ (fun i => (H (u i)).1)
  refine ⟨u,inc,?_,?_⟩
  · rintro (_|i)
    · exact (H 0).2.1
    · exact (H (u i)).2.1
  · rintro i (_|j) ij
    · omega
    · exact (H (u j)).2.2 _ (inc.monotone (Nat.lt_succ_iff.mp ij))

private theorem tower_split {g : ℕ → ℕ} (mono : Monotone g) :
    (∃ d N, ∀ i ≥ N, g i = d) ∨ (∀ b, ∃ N, ∀ i ≥ N, b < g i) := by
  by_cases big : ∀ i, ∃ j, g i < g j
  · right
    intro b
    induction b with
    | zero =>
      obtain ⟨j,l⟩ := big 0
      exact ⟨j,fun i hi => lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) l) (mono hi)⟩
    | succ b ih =>
      obtain ⟨N,H⟩ := ih
      obtain ⟨j,l⟩ := big N
      exact ⟨j,fun i hi => lt_of_lt_of_le (show b+1 < g j by have := H N le_rfl; omega) (mono hi)⟩
  left
  obtain ⟨N,H⟩ := not_forall.mp big
  exact ⟨g N,N,fun i hi => le_antisymm (le_of_not_gt (fun l => H ⟨i,l⟩)) (mono hi)⟩

def Separated (B x h : ℕ → ℕ) : Prop :=
  (∀ i, 1 < h i ∧ Rough 2 (h i)) ∧
    ∀ i j, i < j → Rough (max (x i) (B (x i))) (h j)

def Patterns (B x g h : ℕ → ℕ) : Prop :=
  (∀ i j, i < j → 2 * x i ∣ x j) ∨ (Separated B x h ∧
    ((∃ d, 0 < d ∧ (∀ i, g i = d) ∧ StrictMono h ∧ Good (Set.range h)) ∨
      ∀ i j, i < j → (B (x i)+1)*g i < g j))

variable {S : Set ℕ} {x g h : ℕ → ℕ}

/-- The entire sequence may first be thinned inside the original set. -/
theorem patterns (B : ℕ → ℕ) (I : S.Infinite) (G : Good S) :
    ∃ x g h, Frame S x g h ∧ Patterns B x g h := by
  obtain ⟨x,g,h,F⟩ := frame I
  by_cases chain : ∀ n, ∃ j, n ≤ j ∧ h j = 1
  · obtain ⟨u,mu,one,_⟩ := choose_far (P:=fun j => h j = 1) (Q:=fun _ _ => True)
      chain (fun _ => ⟨0,by simp⟩)
    exact ⟨_,_,_,F.sub mu,Or.inl (fun i j lt => F.even G (mu lt) (one i))⟩
  obtain ⟨n,N⟩ := not_forall.mp chain
  obtain ⟨m,M⟩ := F.clean 2
  let P := fun j => 1 < h j ∧ Rough 2 (h j)
  have Pbig (j : ℕ) (hj : n+m ≤ j) : P j := by
    have ne : h j ≠ 1 := fun e => N ⟨j,by omega,e⟩
    exact ⟨by have := F.hp j; omega,M j (by omega)⟩
  let Q := fun i j => Rough (max (x i) (B (x i))) (h j)
  have clean (i : ℕ) : ∃ a, ∀ j ≥ a, Q i j := F.clean _
  have mono : Monotone g := by
    intro i j ij
    rcases lt_or_eq_of_le ij with l|e
    · exact Nat.le_of_dvd (F.gp j) (F.tower l)
    · rw [e]
  rcases tower_split mono with ⟨d,D,hd⟩|big
  · obtain ⟨u,mu,H,R⟩ := choose_far (P:=fun j => P j ∧ g j = d) (Q:=Q)
      (fun i => ⟨i+n+m+D,by omega,Pbig _ (by omega),hd _ (by omega)⟩) clean
    have dp : 0 < d := by rw [← (H 0).2];exact F.gp _
    have e (i : ℕ) : d*h (u i) = x (u i) := by rw [← (H i).2];exact F.split _
    have inc : StrictMono (h ∘ u) := by
      intro i j ij
      have v : d * h (u i) < d * h (u j) := by rw [e,e]; exact F.grows (mu ij)
      exact Nat.lt_of_mul_lt_mul_left v
    refine ⟨_,_,_,F.sub mu,Or.inr ⟨⟨fun i => (H i).1,R⟩,Or.inl
      ⟨d,dp,fun i => (H i).2,inc,?_⟩⟩⟩
    intro L law U ne sub
    refine pull G dp L law U ne ?_
    intro y hy
    obtain ⟨i,rfl⟩ := sub hy
    change d * h (u i) ∈ S
    rw [e]
    exact F.inside _
  · let T := fun i j => Q i j ∧ (B (x i)+1)*g i < g j
    have late (i : ℕ) : ∃ a, ∀ j ≥ a, T i j := by
      obtain ⟨a,A⟩ := clean i
      obtain ⟨b,C⟩ := big ((B (x i)+1)*g i)
      exact ⟨a+b,fun j hj => ⟨A _ (by omega),C _ (by omega)⟩⟩
    obtain ⟨u,mu,H,R⟩ := choose_far (P:=P) (Q:=T)
      (fun i => ⟨i+n+m,by omega,Pbig _ (by omega)⟩) late
    exact ⟨_,_,_,F.sub mu,Or.inr ⟨⟨H,fun i j ij => (R i j ij).1⟩,
      Or.inr (fun i j ij => (R i j ij).2)⟩⟩

theorem bacher_patterns_iff (B : ℕ → ℕ) :
    (∃ S : Set ℕ, S.Infinite ∧ (∀ t ∈ S, 0 < t) ∧ Good S) ↔
      ∃ x g h, Good (Set.range x) ∧ Frame (Set.range x) x g h ∧ Patterns B x g h := by
  constructor
  · rintro ⟨S,I,_,G⟩
    obtain ⟨x,g,h,F,H⟩ := patterns B I G
    have sub : Set.range x ⊆ S := by rintro _ ⟨i,rfl⟩; exact F.inside i
    exact ⟨x,g,h,fun L law U ne s => G L law U ne (s.trans sub),
      ⟨F.grows,fun i => ⟨i,rfl⟩,F.gp,F.hp,F.split,F.fixed⟩,H⟩
  · rintro ⟨x,g,h,G,F,_⟩
    refine ⟨Set.range x,Set.infinite_range_of_injective F.grows.injective,?_,G⟩
    rintro _ ⟨i,rfl⟩
    exact F.pos i

#print axioms patterns
#print axioms bacher_patterns_iff
end BCert.Residues
