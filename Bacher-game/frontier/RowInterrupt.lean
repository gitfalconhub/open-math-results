import PartnerVariation

/-!
The row toggle by itself allows arbitrary complementary half words.
Here we retain the last interruption of that toggle, starting at the
first block. In particular the initial block counts even when no
ordinary interruption ever occurs.
-/
namespace BCert.Row12.Interrupt
open Progression
variable {L : Set Pos} {i r t n a b : ℕ}

def col (i r t : ℕ) := i*t + 2*r

def Block (L : Set Pos) (i r t : ℕ) : Prop :=
  E L (i-1) (col i r t) ∨ E L i (col i r t-1) ∨ H L i (col i r t-1)

/-- A time stamp of 0 or 1 encodes the initial value. Otherwise
    the time is the last interruption before or at n. -/
structure Stamp (L : Set Pos) (i r n t : ℕ) : Prop where
  bound : t ≤ n
  cause : 2 ≤ t → Block L i r t
  clear : ∀ u, 2 ≤ u → t<u → u≤n → ¬Block L i r u
  read : ∀ u, 1 ≤ u → t≤u → u≤n → (E L i (col i r u) ↔ (u+t)%2=1)

private theorem beyond (pr : 0<r) (ht : 2≤t) : 2*i < col i r t := by
  have h := Nat.mul_le_mul_left i ht
  unfold col
  omega

theorem step (law : IsPSet L) (hi : 2 ≤ i) (pr : 0<r) (ht : 1≤t) :
    E L i (col i r (t+1)) ↔ ¬Block L i r (t+1) ∧ ¬E L i (col i r t) := by
  rw [stepE law hi (beyond pr (by omega : 2≤t+1)),Block,
    show col i r (t+1)-i=col i r t by unfold col;rw [Nat.mul_succ];omega]
  tauto

theorem stamp (law : IsPSet L) (hi : 2 ≤ i) (pr : 0<r) (hn : 1≤n) :
    ∃ t, Stamp L i r n t := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases init : n=0
    · subst n
      by_cases h : E L i (col i r 1)
      · refine ⟨0,by decide,by omega,fun _ _ _ _ => by omega,?_⟩
        intro u lo _ up
        have : u=1 := by omega
        subst u
        exact ⟨fun _ => rfl,fun _ => h⟩
      · refine ⟨1,le_rfl,by omega,fun _ _ _ _ => by omega,?_⟩
        intro u lo _ up
        have : u=1 := by omega
        subst u
        exact ⟨fun x => (h x).elim,fun _ => by omega⟩
    have pos : 1≤n := by omega
    have s := step law hi pr pos
    by_cases c : Block L i r (n+1)
    · refine ⟨n+1,le_rfl,fun _ => c,fun _ _ _ _ => by omega,?_⟩
      intro u _ lo up
      have : u=n+1 := by omega
      subst u
      exact ⟨fun x => ((s.mp x).1 c).elim,fun _ => by omega⟩
    obtain ⟨t,h⟩ := ih pos
    refine ⟨t,le_trans h.bound (Nat.le_succ _),h.cause,?_,?_⟩
    · intro u hu gt up
      by_cases e : u=n+1
      · exact e.symm ▸ c
      exact h.clear u hu gt (by omega)
    intro u hu gt up
    by_cases e : u=n+1
    · subst u
      rw [s,h.read n pos h.bound le_rfl,and_iff_right c]
      omega
    exact h.read u hu gt (by omega)

private theorem ordered (x : Stamp L i r n a) (y : Stamp L i r n b) : b ≤ a := by
  by_contra h
  by_cases big : 2≤b
  · exact x.clear b big (by omega) y.bound (y.cause big)
  have z := y.bound
  have eq := (x.read 1 le_rfl (by omega) (by omega)).symm.trans
    (y.read 1 le_rfl (by omega) (by omega))
  omega

theorem unique (x : Stamp L i r n a) (y : Stamp L i r n b) : a=b :=
  le_antisymm (ordered y x) (ordered x y)

/-- Output of the actual four-pile probe, including the onset convention. -/
theorem probe {k : ℕ} (h : Stamp L (2*k) r (2*k+2) t) :
    Probe L 1 k r ↔ t%2=1 := by
  have q := h.read (2*k+2) (by omega) h.bound le_rfl
  rw [show (2*k+2+t)%2=t%2 by omega] at q
  unfold Probe
  unfold E P col at q
  rw [show 2*(2*k*(2*k+2)+2*r)=4*(1*(r+2*k*(1*k+1))) by ring,
    show 2*(2*k)=4*(1*k) by ring] at q
  exact q

#print axioms step
#print axioms stamp
#print axioms unique
#print axioms probe
end BCert.Row12.Interrupt
