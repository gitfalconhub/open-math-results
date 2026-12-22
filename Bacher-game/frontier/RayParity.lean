import Reflect
import RatioPass
import RayGap

/- Combine two pair tests on a single parity class. The triple row
   will be held fixed modulo twice the smaller pile. -/
namespace BCert.RayProjection
open PairWindow (pair)
variable {L : Set Pos} {a b u v x y : ℕ}

theorem parameters (ha : 2 ≤ a) (even : a%2=0)
    (ray : b%a=1 ∨ b%a=a-1) : a.Coprime b ∧ b%2=1 := by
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

/-- Arbitrarily large simultaneous representatives, with parity as
    the only compatibility condition. -/
theorem lift (pos : 0<a) (pb : 0<b) (cop : a.Coprime b) (par : u%2=v%2)
    (M : ℕ) : ∃ x > M, x ≡ u [MOD 2*a] ∧ x ≡ v [MOD 2*b] := by
  obtain ⟨k,h,g⟩ := Nat.chineseRemainder cop (u/2) (v/2)
  let y := k+a*b*(M+1)
  have gt : M < y := by
    have t := Nat.le_mul_of_pos_left (M+1) (Nat.mul_pos pos pb)
    unfold y
    omega
  have roll {d z : ℕ} (dv : d ∣ a*b) (rel : k ≡ z/2 [MOD d]) (e : u%2=z%2) :
      2*y+u%2 ≡ z [MOD 2*d] := by
    have r : y ≡ z/2 [MOD d] := by
      have w := (dvd_mul_of_dvd_left dv (M+1)).modEq_zero_nat
      exact (rel.add w).trans (by rw [Nat.add_zero])
    have t := (r.mul_left' 2).add_right (u%2)
    rwa [show 2*(z/2)+u%2=z by omega] at t
  exact ⟨2*y+u%2,by omega,roll (dvd_mul_right _ _) h rfl,roll (dvd_mul_left _ _) g par⟩

def Safe (a x : ℕ) : Prop := a ∣ 2*x → 2*a ∣ x

theorem safe_same (e : x ≡ y [MOD 2*a]) : Safe a x ↔ Safe a y := by
  unfold Safe
  rw [(e.mul_left 2).dvd_iff (dvd_mul_left a 2),e.dvd_iff (dvd_refl _)]

theorem partner (law : IsPSet L) (large : 2 < b) (odd : b%2=1) (u : ℕ) :
    ∃ v > 0, u%2=v%2 ∧ pair v b ∈ L ∧ Safe b v := by
  by_cases ev : u%2=0
  · refine ⟨2*b,by omega,by omega,?_,fun _ => dvd_refl _⟩
    rw [PairWindow.swap]
    exact (PairWindow.scaled_pair law (by omega : 0<b) (by decide : 0<2)).mpr rfl
  refine ⟨2*b-1,by omega,by omega,?_,?_⟩
  · have p : pair 1 (b-1) ∈ L := by
      simpa using (PairWindow.scaled_pair law (by decide : 0<1)
        (by omega : 0<b-1)).mpr (by omega)
    have q := PairWindow.subtract law 1 (b-1) (by decide) (by omega)
    rw [show 1+(b-1)=b by omega] at q
    rw [show 2*b-1=b-1+b by omega,PairWindow.subtract law _ _ (by omega) (by omega),
      PairWindow.swap (b-1) b,q,not_not]
    exact p
  · intro bad
    have d : b ∣ 2 := by
      have z : b ∣ 2*b*2 := dvd_mul_of_dvd_left (dvd_mul_left b 2) 2
      rw [show 2*b*2=2*(2*b-1)+2 by omega] at z
      exact (Nat.dvd_add_right bad).mp z
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega

#print axioms parameters
#print axioms lift
#print axioms safe_same
#print axioms partner
end BCert.RayProjection
