import CopyTower

namespace BCert.Copies
open Residues
variable {S A : Set ℕ} {x g h : ℕ → ℕ} {k r : ℕ}

/-- A single prime must recur with unbounded exponent in the common parts. -/
def Accumulates (p : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ t n : ℕ, ∃ N, ∀ j ≥ N, p^n * g t ∣ g j

private theorem accumulates {p : ℕ} (F : Frame S x g h) (i : ℕ)
    (next : ∀ j ≥ i, ∃ l > j, p * g j ∣ g l) : Accumulates p g := by
  intro t n
  induction n with
  | zero => exact ⟨t+1,fun j hj => by rw [pow_zero,one_mul];exact F.tower (by omega)⟩
  | succ n ih =>
    obtain ⟨N,H⟩ := ih
    obtain ⟨l,_,m⟩ := next (i+N) (by omega)
    refine ⟨l,?_⟩
    intro j jge
    rw [pow_succ',Nat.mul_assoc]
    have dv : p * (p^n * g t) ∣ g l := by
      exact dvd_trans (Nat.mul_dvd_mul_left p (H (i+N) (by omega))) m
    rcases lt_or_eq_of_le jge with lt|eq
    · exact dvd_trans dv (F.tower lt)
    rwa [←eq]

private theorem divisors {q : ℕ} (small : r ∣ 12)
    (bad : ¬q.Coprime (2*r)) : 2 ∣ q ∨ 3 ∣ q := by
  by_contra! e
  have table : ∀ z : Fin 24, ¬2 ∣ z.val → ¬3 ∣ z.val → z.val.Coprime 24 := by decide
  have h := table ⟨q%24,by omega⟩ (by change ¬ _ ∣ _ % _; omega) (by change ¬ _ ∣ _ % _; omega)
  have cop : q.Coprime 24 := (Nat.mod_modEq q 24).gcd_eq.symm.trans h.gcd_eq_one
  exact bad (cop.of_dvd_right (Nat.mul_dvd_mul_left 2 small))

theorem recurring (F : Frame S x g h) (small : r ∣ 12)
    (step : ∀ i, ∃ N, ∀ j ≥ N, i < j ∧ ¬(g j/g i).Coprime (2*r)) :
    Accumulates 2 g ∨ (3 ∣ r ∧ Accumulates 3 g) := by
  by_cases twos : ∀ i : ℕ, ∃ j > i, 2 * g i ∣ g j
  · exact Or.inl (accumulates F 0 (fun i _ => twos i))
  obtain ⟨i,no⟩ := not_forall.mp twos
  have localStep (j : ℕ) (ge : i ≤ j) :
      ∃ l > j, 3 * g j ∣ g l ∧ 3 ∣ r := by
    obtain ⟨N,H⟩ := step j
    obtain ⟨lt,v⟩ := H N le_rfl
    have odd : ¬2 ∣ g N/g j := by
      intro e
      have dv : g i ∣ g j := by
        rcases lt_or_eq_of_le ge with t|t
        · exact F.tower t
        rw [t]
      apply no
      refine ⟨N,by omega,?_⟩
      have h := Nat.mul_dvd_mul e dv
      rwa [Nat.mul_comm (g N/g j),Nat.mul_div_cancel' (F.tower lt)] at h
    have dz := (divisors small v).resolve_left odd
    refine ⟨N,lt,?_,?_⟩
    · have h := Nat.mul_dvd_mul dz (dvd_refl (g j))
      rwa [Nat.mul_comm (g N/g j),Nat.mul_div_cancel' (F.tower lt)] at h
    have t : ∀ z : Fin 13, z.val ∣ 12 → ¬3 ∣ z.val → z.val ∣ 4 := by decide
    by_contra e
    have le := Nat.le_of_dvd (by decide : 0 < 12) small
    have dd : r ∣ 4 := t ⟨r,by omega⟩ small e
    have ok : ∀ z : Fin 8, ¬2 ∣ z.val → z.val.Coprime 8 := by decide
    let u := g N/g j
    have o : ¬2 ∣ u := odd
    have z := ok ⟨u%8,by omega⟩ (by change ¬ _ ∣ _ % _; omega)
    have cop : u.Coprime 8 := (Nat.mod_modEq u 8).gcd_eq.symm.trans z.gcd_eq_one
    exact v (cop.of_dvd_right (Nat.mul_dvd_mul_left 2 dd))
  obtain ⟨_,_,_,e⟩ := localStep i le_rfl
  right
  refine ⟨e,accumulates F i ?_⟩
  intro j ge
  obtain ⟨l,lt,m,_⟩ := localStep j ge
  exact ⟨l,lt,m⟩

#print axioms recurring
end BCert.Copies
