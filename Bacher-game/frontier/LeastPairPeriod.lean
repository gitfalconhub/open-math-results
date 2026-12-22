import LeastPairRows

/-! Exact onset and least period for the (7,12) row. The three consecutive
P entries at residues 11,12,13 give a unique marker in every period.
The value at 17 disagrees with the periodic continuation. -/
namespace BCert.LeastPair
open EvenRay (triple)
variable {L : Set Pos} {n : ℕ}

def residue (r : ℕ) : Prop :=
  r=2 ∨ r=8 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=16 ∨ r=22

theorem exact_mask (law : IsPSet L) (hi : 18≤n) :
    triple L 7 12 n ↔ residue (n%24) := by
  rw [exact_row law (by omega : 0<n),bit,if_neg (by decide : ¬(19:ℕ)=3),
    if_neg (by omega : ¬n<18)]
  have hm : n%24<24 := Nat.mod_lt n (by decide)
  generalize n%24=r at hm ⊢
  unfold residue
  interval_cases r <;> decide +kernel

private theorem marker (law : IsPSet L) (hi : 18≤n) :
    triple L 7 12 n ∧ triple L 7 12 (n+1) ∧ triple L 7 12 (n+2) ↔ n%24=11 := by
  rw [exact_mask law hi,exact_mask law (by omega : 18≤n+1),
    exact_mask law (by omega : 18≤n+2),show (n+1)%24=(n%24+1)%24 by omega,
    show (n+2)%24=(n%24+2)%24 by omega]
  have hm : n%24<24 := Nat.mod_lt n (by decide)
  generalize n%24=r at hm ⊢
  unfold residue
  interval_cases r <;> decide +kernel

theorem period_iff (law : IsPSet L) (N p : ℕ) (pp : 0 < p) :
    (∀ n : ℕ, N≤n → (triple L 7 12 (n+p) ↔ triple L 7 12 n)) ↔
    18≤N ∧ 24 ∣ p := by
  constructor
  · intro step
    let x := 24*(N+1)+11
    have high : 18≤x ∧ N≤x ∧ x%24=11 := by unfold x; omega
    obtain ⟨u,v,w⟩ := (marker law high.1).mpr high.2.2
    have v' := (step (x+1) (by omega)).mpr v
    have w' := (step (x+2) (by omega)).mpr w
    rw [show x+1+p=x+p+1 by omega] at v'
    rw [show x+2+p=x+p+2 by omega] at w'
    have f := (marker law (by omega : 18≤x+p)).mp ⟨(step x high.2.1).mpr u,v',w'⟩
    have dz : p%24=0 := by omega
    refine ⟨?_,Nat.dvd_iff_mod_eq_zero.mpr dz⟩
    by_contra low
    have u17 : triple L 7 12 17 := (exact_row law (by decide : 0<17)).mpr (by decide +kernel)
    have bad := (exact_mask law (by omega : 18≤17+p)).mp ((step 17 (by omega)).mpr u17)
    rw [show (17+p)%24=17 by omega] at bad
    unfold residue at bad
    omega
  · rintro ⟨hi,dv⟩ n hn
    have h := Nat.dvd_iff_mod_eq_zero.mp dv
    rw [exact_mask law (by omega : 18≤n+p),exact_mask law (by omega : 18≤n),
      show (n+p)%24=n%24 by omega]

#print axioms exact_mask
#print axioms period_iff
end BCert.LeastPair
