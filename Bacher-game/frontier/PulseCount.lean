import PulseTriple

/-! Count only edges that have the same orientation at every future reading. -/
namespace BCert.Row12.Neighbors
open Window Classical
noncomputable section
variable {L : Set Pos} {k a N m t : ℕ}

def kept (L : Set Pos) (k r : ℕ) : ℕ :=
  if (∀ t, k/3-1 ≤ t → ¬Travel.sample L k t r ∧ Travel.sample L k t (r+1)) ∨
      (∀ t, k/3-1 ≤ t → Travel.sample L k t r ∧ ¬Travel.sample L k t (r+1))
  then 1 else 0

theorem retained.cost (h : retained L k a) : kept L k a + kept L k (a+1) = 2 := by
  unfold kept
  rw [if_pos (.inl (fun t p => ⟨(h t p).1,(h t p).2.1⟩)),
      if_pos (.inr (fun t p => ⟨(h t p).2.1,(h t p).2.2⟩))]

theorem kept_le (L : Set Pos) (k a m : ℕ) (ht : k/3-1 ≤ t) :
    total (kept L k) a m ≤ changes (Travel.sample L k t) a m := by
  unfold changes
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [total,total]
    apply Nat.add_le_add ih
    unfold kept delta
    split
    · rename_i ok
      rw [if_neg]
      intro eq
      rcases ok with f|g
      · exact (f t ht).1 (eq.mpr (f t ht).2)
      exact (g t ht).2 (eq.mp (g t ht).1)
    exact Nat.zero_le _

theorem Tracks.six (tr : Tracks L k N) (law : IsPSet L)
    (lo : 21 ≤ a) (fit : a+6 ≤ N) (mod : a%4=1) :
    2 ≤ total (kept L k) a 6 := by
  rcases tr.pair law lo fit mod with p|p
  · have h := retained.cost p
    simp only [total,Nat.add_zero]
    omega
  have h := retained.cost p
  rw [show a+4+1=a+5 by omega] at h
  simp only [total,Nat.add_zero]
  omega

theorem Tracks.persistent (tr : Tracks L k N) (law : IsPSet L)
    (lo : 21 ≤ a) (fit : a+8*m+6 ≤ N) (mod : a%4=1) :
    2*(m+1) ≤ total (kept L k) a (8*m+6) := by
  induction m with
  | zero => simpa using tr.six law lo (by simpa using fit) mod
  | succ m ih =>
    have x := tr.six law (by omega : 21≤a+8*m.succ) (by omega) (by omega)
    have h := ih (by omega)
    have y := mono (c:=kept L k) (a:=a) (by omega : 8*m+6≤8*m.succ)
    rw [splitCost (l:=8*m.succ) (by omega : 8*m.succ≤8*m.succ+6),Nat.add_sub_cancel_left]
    omega

theorem permanent (law : IsPSet L) (none : ¬Progression.Family) (m : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%12=11 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        27+8*m<k ∧ 2*(m+1) ≤ total (kept L k) 21 (8*m+6) := by
  obtain ⟨d,pd,ps⟩ := primes law none (21+8*m+6)
  refine ⟨d,pd,fun u => ?_⟩
  obtain ⟨p,gt,hp,mod,ok⟩ := ps u
  refine ⟨p,gt,hp,mod,fun j => ?_⟩
  have h := ok j
  exact ⟨by have := h.high;omega,h.persistent law (by decide) le_rfl (by decide)⟩

theorem family_if_few (law : IsPSet L) (m u : ℕ)
    (cap : ∀ p, u < p → p.Prime → p%12=11 →
      changes (Travel.sample L p (p/3-1)) 21 (8*m+6) < 2*(m+1)) :
    Progression.Family := by
  by_contra none
  obtain ⟨_,_,find⟩ := permanent law none m
  obtain ⟨p,gt,hp,mod,good⟩ := find u
  have h := (good 0).2
  simp only [Nat.mul_zero,Nat.zero_add,pow_one] at h
  exact (not_lt.mpr (le_trans h (kept_le L p 21 _ le_rfl))) (cap p gt hp mod)

#print axioms retained.cost
#print axioms kept_le
#print axioms Tracks.six
#print axioms Tracks.persistent
#print axioms permanent
#print axioms family_if_few
end
end BCert.Row12.Neighbors
