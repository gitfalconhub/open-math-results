import RayMiddle
import EvenRay

/- Further infinite families. The two residual heaps differ by two,
   so the first mask has period dividing their sum. -/
namespace BCert.EvenRay
open Multiset
variable {L : Set Pos} {a b k n : ℕ}

private theorem near_coprime (pk : 0<k)
    (side : b=2*k-1 ∨ b=2*k+1) : (4*k).Coprime b := by
  apply Nat.coprime_of_dvd
  intro p prime pa pb
  have two : p ∣ 2 := by
    rcases side with eq|eq
    · exact (Nat.dvd_add_right (dvd_mul_of_dvd_right pb 2)).mp
        (by rwa [show 2*b+2=4*k by omega])
    · exact (Nat.dvd_add_right pa).mp
        (by rw [show 4*k+2=2*b by omega];exact dvd_mul_of_dvd_right pb 2)
  have pe : p=2 := le_antisymm (Nat.le_of_dvd (by decide) two) prime.two_le
  rw [pe] at pb
  omega

private theorem near (pk : 0<k)
    (ray : b%(4*k)=2*k-1 ∨ b%(4*k)=2*k+1) :
    (4*k).Coprime b ∧ b%2=1 := by
  have c := near_coprime pk ray
  have odd : (4*k*(b/(4*k)))%2=0 := by
    rw [Nat.mul_mod,show 4*k%2=0 by omega];simp
  have eq := Nat.mod_add_div b (4*k)
  exact ⟨(show b.Coprime (4*k) from
    (Nat.mod_modEq b (4*k)).symm.gcd_eq.trans c.symm.gcd_eq_one).symm,by omega⟩

private theorem start (law : IsPSet L) (pk : 0<k) (size : a=4*k)
    (side : b=2*k-1 ∨ b=2*k+1) :
    Clock a ((a+b)*(2*a+b)) (triple L a b) := by
  let u := 2*k-1
  have pu : 0<u := by unfold u;omega
  have odd : u%2=1 := by unfold u;omega
  have eq : a=u+(u+2) := by unfold u;omega
  let T := Two.threshold u+(u+2)
  have big : a<T := by unfold T Two.threshold;rw [eq];ring_nf;omega
  have ub : T≤a^2 := by unfold T Two.threshold;rw [eq];ring_nf;omega
  have clock : Repeats a T (triple L u (u+2)) := by
    rw [eq]
    exact consecutive law odd
  have cp : a.Coprime b := by rw [size]; exact near_coprime pk side
  have h := from_sum law pu (by omega : u<u+2) eq
    (by unfold u;omega : b=u ∨ b=u+2) cp big clock
  have pb : 0<b := by omega
  have ab := Nat.le_mul_of_pos_right a pb
  have bd : T+a+(a+b)*a ≤ (a+b)*(2*a+b) := by
    rw [show (a+b)*(2*a+b)=a^2+2*(a*b)+b^2+(a+b)*a by ring]
    omega
  exact fun n hn => h n (le_trans bd hn)

private theorem middle_tail (law : IsPSet L) (pk : 0<k) (size : a=4*k)
    (hb : 0<b) (ray : b%a=2*k-1 ∨ b%a=2*k+1) :
    Clock a ((a+b)*(2*a+b)) (triple L a b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases base : b<a
    · rw [Nat.mod_eq_of_lt base] at ray
      exact start law pk size ray
    have facts : a.Coprime b ∧ b%2=1 := by
      rw [size] at ray ⊢
      exact near pk ray
    obtain ⟨cop,odd⟩ := facts
    have lt : a<b := by omega
    have same : (b-a)%a=b%a := by
      rw [←Nat.add_mod_right (b-a) a,Nat.sub_add_cancel lt.le]
    have prev := ih (b-a) (by omega) (by omega) (by rwa [same])
    have large : b<(a+(b-a))*(2*a+(b-a)) :=
      lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by omega : 0<a+(b-a)))
    have eq : (a+(b-a))*(2*a+(b-a))+2*a*(a+b)=(a+b)*(2*a+b) := by
      generalize hy : b-a = y
      rw [show b=y+a by omega]
      ring
    rw [←eq]
    exact next_row law (by omega) (by omega) lt cop odd large prev

/-- When a=4k, the two additional classes 2k±1 admit the period 2a. -/
theorem middle_period (law : IsPSet L) (pk : 0<k) (size : a=4*k) (hb : 0<b)
    (ray : b%a=2*k-1 ∨ b%a=2*k+1) (hn : (a+b)*(2*a+b) ≤ n) :
    ((n+2*a) ::ₘ b ::ₘ a ::ₘ 0 ∈ L ↔ n ::ₘ b ::ₘ a ::ₘ 0 ∈ L) :=
  middle_tail law pk size hb ray n hn

/-- Both unit classes and the two middle classes with a common threshold. -/
theorem four_classes (law : IsPSet L) (pk : 0<k) (size : a=4*k) (hb : 0<b)
    (ray : (b%a=1 ∨ b%a=a-1) ∨ (b%a=2*k-1 ∨ b%a=2*k+1))
    (hn : (a+b)*(2*a+b) ≤ n) :
    ((n+2*a) ::ₘ b ::ₘ a ::ₘ 0 ∈ L ↔ n ::ₘ b ::ₘ a ::ₘ 0 ∈ L) := by
  rcases ray with outer|inner
  · apply period_sharp law (by omega) (by omega) hb outer
    rw [show (a+b)*(2*a+b)=b*(3*a+b)+2*a^2 by ring] at hn
    omega
  exact middle_period law pk size hb inner hn

theorem eight (law : IsPSet L) (odd : b%2=1) (hn : (8+b)*(16+b) ≤ n) :
    ((n+16) ::ₘ b ::ₘ 8 ::ₘ 0 ∈ L ↔ n ::ₘ b ::ₘ 8 ::ₘ 0 ∈ L) :=
  four_classes (a:=8) (b:=b) law (by decide : 0<2) rfl (by omega) (by omega) hn

theorem twelve (law : IsPSet L) (odd : b%2=1) (three : b%3≠0)
    (hn : (12+b)*(24+b) ≤ n) :
    ((n+24) ::ₘ b ::ₘ 12 ::ₘ 0 ∈ L ↔ n ::ₘ b ::ₘ 12 ::ₘ 0 ∈ L) :=
  four_classes (a:=12) (b:=b) law (by decide : 0<3) rfl (by omega) (by omega) hn

#print axioms middle_period
#print axioms four_classes
#print axioms eight
#print axioms twelve
end BCert.EvenRay
