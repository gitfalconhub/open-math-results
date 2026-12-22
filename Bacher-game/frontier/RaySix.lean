import RayResidue
namespace BCert.RayGap

variable {S : Set ℕ} {a b d q r s : ℕ}

/-- One fixed residue recurs arbitrarily far out in the set. -/
def Recurs (S : Set ℕ) (q r : ℕ) := ∀ k, ∃ n ≥ k, n∈S ∧ n%q=r%q

/-- After a threshold, no two members differ by b modulo q. -/
def Avoids (S : Set ℕ) (q b : ℕ) :=
  ∃ m, ∀ x ≥ m, x∈S → ∀ y ≥ m, y∈S → (x+b)%q≠y%q

theorem Avoids.excludes (h : Avoids S q b) (hr : Recurs S q r) (eq : (r+b)%q=s%q) :
    ¬ Recurs S q s := by
  obtain ⟨m,h⟩ := h
  obtain ⟨x,bx,hx,ex⟩ := hr m
  intro hs
  obtain ⟨y,by',hy,ey⟩ := hs m
  apply h x bx hx y by' hy
  rw [ey,←eq,Nat.add_mod x b q,Nat.add_mod r b q,ex]

/-- One of these four lists covers the entire normalized tail. -/
def Three (S : Set ℕ) : Prop :=
  (∃ k, ∀ n ≥ k, n∈S → n%12=0 ∨ n%12=8 ∨ n%12=10) ∨
  (∃ k, ∀ n ≥ k, n∈S → n%12=1 ∨ n%12=8 ∨ n%12=10) ∨
  (∃ k, ∀ n ≥ k, n∈S → n%12=1 ∨ n%12=5) ∨
  (∃ k, ∀ n ≥ k, n∈S → n%12=5 ∨ n%12=8)

theorem of_avoidance (good : Good S) (h6 : 6∈S)
    (sep : ∀ b∈S, b%12=1 ∨ b%12=5 → Avoids S 12 b) : Three S := by
  obtain ⟨k,hk⟩ := initial good h6
  by_cases h5 : Recurs S 12 5
  · obtain ⟨b,_,hb,eb⟩ := h5 0
    obtain ⟨m,hm⟩ := sep _ hb (.inr (by omega))
    obtain ⟨x,bx,hx,ex⟩ := h5 m
    by_cases h1 : Recurs S 12 1
    · obtain ⟨z,bz,hz,ez⟩ := h1 m
      refine .inr (.inr (.inl ⟨k+m,fun n hn nm => ?_⟩))
      have xn := hm x bx hx n (by omega) nm
      have nx := hm n (by omega) nm x bx hx
      have nz := hm n (by omega) nm z bz hz
      have ren := hk n (by omega) nm
      omega
    unfold Recurs at h1
    push Not at h1
    obtain ⟨v,hv⟩ := h1
    refine .inr (.inr (.inr ⟨k+m+v,fun n hn nm => ?_⟩))
    have xn := hm x bx hx n (by omega) nm
    have nx := hm n (by omega) nm x bx hx
    have ren := hk n (by omega) nm
    have n1 := hv n (by omega) nm
    omega
  unfold Recurs at h5
  push Not at h5
  obtain ⟨u,hu⟩ := h5
  by_cases h1 : Recurs S 12 1
  · obtain ⟨b,_,hb,eb⟩ := h1 0
    obtain ⟨m,hm⟩ := sep _ hb (.inl (by omega))
    obtain ⟨x,bx,hx,ex⟩ := h1 m
    refine .inr (.inl ⟨k+m+u,fun n hn nm => ?_⟩)
    have nx := hm n (by omega) nm x bx hx
    have ren := hk n (by omega) nm
    have n5 := hu n (by omega) nm
    omega
  unfold Recurs at h1
  push Not at h1
  obtain ⟨v,hv⟩ := h1
  refine .inl ⟨k+u+v,fun n hn nm => ?_⟩
  have ren := hk n (by omega) nm
  have n5 := hu n (by omega) nm
  have n1 := hv n (by omega) nm
  omega

end BCert.RayGap
