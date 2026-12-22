import PairExtension
import FullPeriod
import BacherTriple

/-! Aligned individual additions, with simultaneous pair and mixed-triple
outcomes. The triple reduction is BacherTriple.scaled_triple_outcome.
The period-divisibility step is BCert.common_factor. -/

namespace BCert
variable {s : Finset ℕ} {N p x y a : ℕ}

/-- A positive successful addition divisible by twice every seed heap.
It is automatically larger than every member of a positive seed. -/
def AlignedHit (s : Finset ℕ) (x : ℕ) : Prop :=
  0<x ∧ Good (insert x (s : Set ℕ)) ∧ ∀ a ∈ s, 2*a ∣ x

theorem AlignedHit.large (hx : AlignedHit s x) (ha : a ∈ s) : a<x := by
  have := Nat.le_of_dvd hx.1 (hx.2.2 a ha)
  have := hx.1
  omega

/-- For aligned heaps, the extra anchor never changes the pair outcome. -/
theorem aligned_triple {L : Set Pos} (law : IsPSet L) (ha : 0<a)
    (hx : 0<x) (hy : 0<y) (dx : 2*a ∣ x) (dy : 2*a ∣ y) :
    BacherTriple.tri a x y ∈ L ↔ PairWindow.pair x y ∈ L := by
  obtain ⟨u,rfl⟩ := dx
  obtain ⟨v,rfl⟩ := dy
  rw [Nat.mul_comm 2 a,Nat.mul_assoc] at hx hy ⊢
  rw [Nat.mul_assoc]
  have pu : 0<2*u := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hx; omega)
  have pv : 0<2*v := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hy; omega)
  rw [BacherTriple.scaled_triple_outcome law ha pu pv]
  simp [PairWindow.pair,BacherTriple.du]

/-- Prescriptions on a finite part of A have arbitrarily large witnesses
inside A, simultaneously for the pair and every triple using one old heap. -/
def MixedExtension (s : Finset ℕ) (A : Set ℕ) : Prop :=
  ∀ T : Finset ℕ, (T : Set ℕ) ⊆ A → ∀ C : ℕ → Prop, ∀ B : ℕ,
    ∃ y ∈ A, B < y ∧ ∀ x ∈ T, x < y ∧ ∀ L : Set Pos, IsPSet L →
      (PairWindow.pair x y ∈ L ↔ C x) ∧
      ∀ a ∈ s, (BacherTriple.tri a x y ∈ L ↔ C x)

/-- The original period suffices. A hit on either end forces the period
itself to be divisible by twice every seed element by common_factor. -/
theorem aligned_period (pos : ∀ a ∈ s, 0<a)
    (step : ∀ z ≥ N, Good (insert (z+p) (s : Set ℕ)) ↔ Good (insert z (s : Set ℕ)))
    (x : ℕ) (big : max 1 N ≤ x) : AlignedHit s (x+p) ↔ AlignedHit s x := by
  constructor
  · rintro ⟨px,H,D⟩
    have M := Finset.lcm_dvd_iff.mp (common_factor pos step (by omega) px H D)
    exact ⟨by omega,(step x (by omega)).mp H,fun a ha => (Nat.dvd_add_left (M a ha)).mp (D a ha)⟩
  · rintro ⟨px,H,D⟩
    have M := Finset.lcm_dvd_iff.mp (common_factor pos step (by omega) px H D)
    exact ⟨by omega,(step x (by omega)).mpr H,fun a ha => Nat.dvd_add (D a ha) (M a ha)⟩

theorem mixed_iff (pos : ∀ a ∈ s, 0<a) :
    {x | AlignedHit s x}.Infinite ↔
      ∃ A : Set ℕ, A.Infinite ∧ (∀ x ∈ A, AlignedHit s x) ∧ MixedExtension s A := by
  constructor
  · intro many
    obtain ⟨N,p,hp,H⟩ := extension_periodic_finset s pos
    have per : EventuallyPeriodic (AlignedHit s) := ⟨max 1 N,p,hp,aligned_period pos H⟩
    obtain ⟨A,I,F,R⟩ := ((universal_pairs_iff per).mp many).extension
    refine ⟨A,I,fun x hx => (F x hx).2,?_⟩
    intro T sub C B
    obtain ⟨y,hy,l,H⟩ := R T sub C B
    refine ⟨y,hy,l,?_⟩
    intro x hx
    obtain ⟨lt,K⟩ := H x hx
    have X := (F x (sub hx)).2
    have Y := (F y hy).2
    refine ⟨lt,fun L law => ⟨K L law,?_⟩⟩
    intro a ha
    exact (aligned_triple law (pos a ha) X.1 Y.1 (X.2.2 a ha) (Y.2.2 a ha)).trans (K L law)
  · rintro ⟨A,I,F,_⟩
    exact I.mono (fun x hx => F x hx)

/-- One finite tail window of the original admission period is both
necessary and sufficient. No joint goodness of two additions is claimed. -/
theorem mixed_window_iff (pos : ∀ a ∈ s, 0<a) (hp : 0<p)
    (step : ∀ z ≥ N, Good (insert (z+p) (s : Set ℕ)) ↔ Good (insert z (s : Set ℕ))) :
    (∃ A : Set ℕ, A.Infinite ∧ (∀ x ∈ A, AlignedHit s x) ∧ MixedExtension s A) ↔
    ∃ y : ℕ, max 1 N ≤ y ∧ y < max 1 N + p ∧ AlignedHit s y := by
  rw [← mixed_iff pos]
  have H := aligned_period pos step
  let T := max 1 N
  constructor
  · intro many
    obtain ⟨x,hx,l⟩ := many.exists_gt T
    let y := T+(x-T)%p
    have lo : T ≤ y := Nat.le_add_right _ _
    have eq : y+p*((x-T)/p)=x := by
      dsimp [y]
      rw [Nat.add_assoc,Nat.mod_add_div]
      omega
    refine ⟨y,lo,Nat.add_lt_add_left (Nat.mod_lt _ hp) _,?_⟩
    apply (repeatPeriod H y lo ((x-T)/p)).mp
    rw [eq]
    exact hx
  · rintro ⟨y,lo,_,hy⟩
    rw [Set.infinite_iff_exists_gt]
    intro b
    have ub : b+1 ≤ p*(b+1) := by
      simpa using Nat.mul_le_mul_right (b+1) (show 1≤p from hp)
    exact ⟨y+p*(b+1),(repeatPeriod H y lo (b+1)).mpr hy,by omega⟩

#print axioms aligned_triple
#print axioms aligned_period
#print axioms mixed_iff
#print axioms mixed_window_iff

end BCert
