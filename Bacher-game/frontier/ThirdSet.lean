import ThirdAnchor

namespace BCert.Single
variable {L : Set Pos} {M p a x j d : ℕ} {s : List ℕ}

theorem pair_hits (law : IsPSet L) (mem : a ∈ s) (hit : Extends s x)
    (step : ∀ y ≥ M, Extends s (y+p) ↔ Extends s y) (big : M ≤ x) :
    ∀ k : ℕ, PairWindow.pair a (x+p*k) ∈ L := by
  intro k
  obtain ⟨_,fresh,g⟩ := (repeatPeriod step x big k).mpr hit
  have ne : a ≠ x+p*k := by intro e;exact fresh (e ▸ mem)
  have t := g L law {a,x+p*k} (by simp) (by
    intro y hy
    change y ∈ ({a,x+p*k} : Finset ℕ) at hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact List.mem_cons.mpr (.inr mem)
    exact List.mem_cons_self)
  rw [Finset.insert_val_of_notMem (by simpa using ne),Finset.singleton_val] at t
  exact t

theorem restricted (pa : 0<a) (mem : a ∈ s)
    (step : ∀ y ≥ M, Extends s (y+p) ↔ Extends s y) (miss : ¬2*a ∣ p) :
    ∀ x ≥ M, Extends s x →
    (∃ w, a=w*3 ∧ 5 ≤ w / Nat.gcd x w ∧ ¬3 ∣ w / Nat.gcd x w) ∧
    (∀ j : ℕ, 3^j ∣ a → 3^j ∣ 3*x) := by
  obtain ⟨L,law⟩ := exists_game
  intro t big hit
  have pass := pair_hits law mem hit step big
  exact ⟨PairWindow.Fibers.restriction law pa hit.1 pass miss,
    (PairWindow.Fibers.consequences law pa hit.1 pass miss).2⟩

/-- A starter with small three-free part forces its full doubled value. -/
theorem anchor_period (pa : 0<a) (mem : a ∈ s) (form : a=d*3^j) (small : d≤4)
    (many : Unbounded s) (step : ∃ M : ℕ, ∀ y ≥ M, Extends s (y+p) ↔ Extends s y) :
    2*a ∣ p := by
  by_contra miss
  obtain ⟨M,per⟩ := step
  obtain ⟨t,big,hit⟩ := many M
  obtain ⟨L,law⟩ := exists_game
  obtain ⟨⟨c,dv,lo,no⟩,_⟩ := PairWindow.Fibers.consequences law pa hit.1
    (pair_hits law mem hit per big.le) miss
  have cp : Nat.Coprime c (3^j) := (Nat.prime_three.coprime_iff_not_dvd.mpr no).symm.pow_right j
  rw [form] at dv
  have pd : 0<d := Nat.pos_of_ne_zero (by intro z;rw [z,Nat.zero_mul] at form;omega)
  have := Nat.le_of_dvd pd (cp.dvd_of_dvd_mul_right dv)
  omega

theorem cancel_three (bound : 2*a ∣ 3*p) (hold : 3^j ∣ p) (top : ¬3^(j+1) ∣ a) :
    2*a ∣ p := by
  obtain ⟨k,e⟩ := bound
  by_cases d : 3 ∣ k
  · obtain ⟨u,rfl⟩ := d
    rw [Nat.mul_left_comm (2*a) 3] at e
    exact ⟨u,Nat.eq_of_mul_eq_mul_left (by decide : 0<3) e⟩
  have cp : Nat.Coprime (3^(j+1)) (2*k) :=
    ((by decide : Nat.Coprime 3 2).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr d)).pow_left _
  have h : 3^(j+1) ∣ 3*p := by rw [pow_succ'];exact Nat.mul_dvd_mul_left _ hold
  rw [e,Nat.mul_comm 2 a,Nat.mul_assoc] at h
  exact (top (cp.dvd_of_dvd_mul_right h)).elim

/-- One member carrying a maximal power of three with cofactor at most
    four forces the entire least common multiple, however large the set. -/
theorem full_lcm (pos : ∀ x ∈ s, 0<x) (mem : a ∈ s) (form : a=d*3^j) (small : d≤4)
    (top : ∀ b ∈ s, ¬3^(j+1) ∣ b)
    (many : Unbounded s) (step : ∃ M : ℕ, ∀ y ≥ M, Extends s (y+p) ↔ Extends s y) :
    s.toFinset.lcm (fun b => 2*b) ∣ p := by
  have dv := anchor_period (pos a mem) mem form small many step
  have h : 3^j ∣ p :=
    dvd_trans (dvd_mul_of_dvd_right (show 3^j ∣ a by rw [form];exact dvd_mul_left _ _) 2) dv
  rw [Finset.lcm_dvd_iff]
  intro b m
  have mb := List.mem_toFinset.mp m
  exact cancel_three (member_dvd many (pos b mb) mb step) h (top b mb)

#print axioms pair_hits
#print axioms restricted
#print axioms anchor_period
#print axioms cancel_three
#print axioms full_lcm
end BCert.Single
