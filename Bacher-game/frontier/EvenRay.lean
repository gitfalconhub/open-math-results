import RayGame

/- Eventual 2a-period on the two unit residue rays in Bacher's game,
   MathOverflow 401753. No claim is made about the least period. -/
namespace BCert.EvenRay
open Multiset
variable {L : Set Pos} {a b n : ℕ}

private theorem facts (ha : 2≤a) (even : a%2=0) (ray : b%a=1 ∨ b%a=a-1) :
    a.Coprime b ∧ b%2=1 := by
  have div := Nat.mod_add_div b a
  have eq : b=1+a*(b/a) ∨ b+1=a*(b/a+1) := by
    rw [Nat.mul_succ]
    omega
  constructor
  · apply Nat.coprime_of_dvd'
    intro p _ pa pb
    rcases eq with e|e
    · exact (Nat.dvd_add_left (dvd_mul_of_dvd_left pa (b/a))).mp (e ▸ pb)
    · exact (Nat.dvd_add_right pb).mp (by rw [e]; exact dvd_mul_of_dvd_left pa _)
  have ev : (a*(b/a))%2=0 := by rw [Nat.mul_mod,even];simp
  omega

private theorem tail (law : IsPSet L) (ha : 2≤a) (even : a%2=0)
    (hb : 0<b) (ray : b%a=1 ∨ b%a=a-1) :
    Clock a (b*(3*a+b)) (triple L a b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    have limit : 3*a+b ≤ b*(3*a+b) := Nat.le_mul_of_pos_left _ hb
    by_cases small : b<a
    · rw [Nat.mod_eq_of_lt small] at ray
      rcases ray with one'|minus
      · subst b
        exact fun n hn => one law ha even n (by omega)
      exact fun n hn => below law ha even (by omega : b+1=a) n (by omega)
    obtain ⟨cop,odd⟩ := facts ha even ray
    have lt : a<b := by omega
    have same : (b-a)%a=b%a := by
      rw [←Nat.add_mod_right (b-a) a,Nat.sub_add_cancel lt.le]
    have prev := ih (b-a) (by omega) (by omega) (by rwa [same])
    have large : b<(b-a)*(3*a+(b-a)) :=
      lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by omega : 0<b-a))
    have eq : (b-a)*(3*a+(b-a))+2*a*(a+b)=b*(3*a+b) := by
      generalize hk : b-a = k
      rw [show b=k+a by omega]
      ring
    rw [←eq]
    exact next_row law ha even lt cop odd large prev

/-- The explicit sufficient threshold b(3a+b). -/
theorem period_sharp (law : IsPSet L) (ha : 2≤a) (even : a%2=0)
    (hb : 0<b) (ray : b%a=1 ∨ b%a=a-1) (hn : b*(3*a+b) ≤ n) :
    ((n+2*a) ::ₘ b ::ₘ a ::ₘ 0 ∈ L ↔ n ::ₘ b ::ₘ a ::ₘ 0 ∈ L) :=
  tail law ha even hb ray n hn

/-- The original quadratic-threshold version. -/
theorem period (law : IsPSet L) (ha : 2≤a) (even : a%2=0)
    (hb : 0<b) (ray : b%a=1 ∨ b%a=a-1) (hn : 3*(a+b)^2 ≤ n) :
    ((n+2*a) ::ₘ b ::ₘ a ::ₘ 0 ∈ L ↔ n ::ₘ b ::ₘ a ::ₘ 0 ∈ L) := by
  apply period_sharp law ha even hb ray
  calc
    _ ≤ (a+b)*(3*(a+b)) := Nat.mul_le_mul (by omega) (by omega)
    _ = 3*(a+b)^2 := by ring
    _ ≤ _ := hn

#print axioms period_sharp
#print axioms period
end BCert.EvenRay
