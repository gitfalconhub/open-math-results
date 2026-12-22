import RayFactor

namespace BCert.RayProjection
open Single
variable {a b p q : ℕ}

private theorem Period.add (h : Period a b p) (g : Period a b q) : Period a b (p+q) := by
  obtain ⟨M,f⟩ := h
  obtain ⟨N,t⟩ := g
  refine ⟨M+N,?_⟩
  intro x big
  rw [←Nat.add_assoc,t _ (by omega),f _ (by omega)]

theorem recover_third (full : Period a b (3*q)) (per : Period a b p)
    (d : 3*q ∣ 3*p) (miss : ¬3*q ∣ p) : Period a b q := by
  obtain ⟨t,e⟩ := (Nat.mul_dvd_mul_iff_left (by decide : 0<3)).mp d
  have rem : t%3≠0 := by
    intro h
    obtain ⟨k,r⟩ := Nat.dvd_of_mod_eq_zero h
    exact miss ⟨k,by rw [e,r];ring⟩
  have step (u : ℕ) (r : u%3=1) (yes : Period a b (q*u)) : Period a b q := by
    have divEq := Nat.mod_add_div u 3
    have eq : q*u=q+3*q*(u/3) := by
      calc
        q*u = q*(1+3*(u/3)) := by rw [show 1+3*(u/3)=u by omega]
        _ = _ := by ring
    rw [eq] at yes
    exact yes.cancel (full.mul _)
  rw [e] at per
  by_cases h : t%3=1
  · exact step t h per
  apply step (t+t) (by omega)
  rw [Nat.mul_add]
  exact per.add per

/-- With unbounded additions in these residue classes, only two values
    of the least period can occur. A single shift decides between them. -/
theorem dichotomy (h : Ray a b) (g : Good (members [b,a])) (many : Unbounded [b,a]) :
    (∀ p, Period a b p ↔ 2*a*b ∣ p) ∨
    (3 ∣ a ∧ ∀ p, Period a b p ↔ (2*a*b)/3 ∣ p) := by
  by_cases no : ¬3 ∣ a
  · exact .inl (fun _ => sharp_coprime h g many no)
  have d := not_not.mp no
  have dv : 3 ∣ 2*a*b := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
  let q := 2*a*b/3
  have e : 3*q=2*a*b := Nat.mul_div_cancel' dv
  obtain ⟨L,law⟩ := exists_game
  have base : Period a b (2*a*b) := (period_hit law h g).mpr (full_step law h (dvd_refl _))
  have bound (u : ℕ) (step : Period a b u) : 3*q ∣ 3*u := by
    rw [e]
    exact (forced h g many step).2
  by_cases short : Period a b q
  · refine .inr ⟨d,?_⟩
    intro u
    refine ⟨fun step => (Nat.mul_dvd_mul_iff_left (by decide : 0<3)).mp (bound u step),?_⟩
    rintro ⟨k,rfl⟩
    exact short.mul k
  left
  intro u
  constructor
  · intro step
    by_contra miss
    rw [←e] at miss base
    exact short (recover_third base step (bound u step) miss)
  rintro ⟨k,rfl⟩
  exact base.mul k

#print axioms recover_third
#print axioms dichotomy
end BCert.RayProjection
