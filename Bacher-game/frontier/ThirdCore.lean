import ThirdUnit
import Scaling

namespace PairWindow.Fibers
variable {L : Set Pos} {s t k w r : ℕ}

/-- The two-pile move is forced. Count it until the final tie. -/
private def value : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | n+1,a,b =>
    if a=b then false else if a<b then !(value n a (b-a)) else !(value n (a-b) b)

private theorem value_ok (law : IsPSet L) {a b n : ℕ}
    (pa : 0<a) (pb : 0<b) (enough : a+b≤n) : pair a b ∈ L ↔ value n a b=true := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    rw [value]
    split
    · subst b
      exact iff_of_false (diag law _ pa) (by decide)
    split
    · have e := subtract law (b-a) a (by omega) pa
      rw [Nat.sub_add_cancel (by omega),swap b a,swap (b-a) a,
        ih (b:=b-a) pa (by omega) (by omega)] at e
      simp [e]
    have e := subtract law (a-b) b (by omega) pb
    rw [Nat.sub_add_cancel (by omega),ih (a:=a-b) (by omega) pb (by omega)] at e
    simp [e]

private def inspect (s : ℕ) : Bool :=
  (List.range (2*s)).all fun u =>
    (List.range' 1 (6*s)).any fun y => (y%(2*s)==u) && !(value 36 (s*3) y)

private theorem first_four {s : ℕ} (ps : 0<s) (lt : s<5) : inspect s=true := by
  rcases (show s=1 ∨ s=2 ∨ s=3 ∨ s=4 by omega) with rfl|rfl|rfl|rfl <;> decide

theorem reduced (law : IsPSet L) (hk : 0<k) (ps : 0<s) (cop : t.Coprime s)
    (same : ∀ y > 0, y ≡ t [MOD 2*s] → pair (k*(s*3)) (k*y) ∈ L) :
    5 ≤ s ∧ ¬3 ∣ s := by
  constructor
  · by_contra! lt
    have c := first_four ps lt
    simp only [inspect,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,
      beq_iff_eq,Bool.not_eq_true'] at c
    obtain ⟨y,mem,e,bad⟩ := c _ (List.mem_range.mpr (Nat.mod_lt t (by omega : 0<2*s)))
    have range := List.mem_range'.mp mem
    have hit := same y (by omega) e
    have unscaled : pair (s*3) y ∈ L := (BacherScaling.scale_iff hk law (pair (s*3) y)).mp hit
    have := (value_ok law (by omega : 0<s*3) (by omega : 0<y)
      (by omega : s*3+y≤36)).mp unscaled
    simp_all
  intro dv
  exact unit_mixed (Z:=True) law hk dv ps cop (fun _ py e => iff_true_intro (same _ py e))

theorem core (law : IsPSet L) (pw : 0<w)
    (same : ∀ y > 0, y ≡ r [MOD 2*w] → pair (w*3) y ∈ L) :
    5 ≤ w / Nat.gcd r w ∧ ¬3 ∣ w / Nat.gcd r w := by
  let k := Nat.gcd r w
  have pk : 0<k := Nat.gcd_pos_of_pos_right r pw
  have ew : k*(w/k)=w := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have er : k*(r/k)=r := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ps : 0<w/k := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.mul_zero] at ew
    omega
  apply reduced law pk ps (Nat.coprime_div_gcd_div_gcd pk)
  intro y py ey
  have e := ey.mul_left' k
  rw [er,Nat.mul_left_comm k 2,ew] at e
  rw [←Nat.mul_assoc,ew]
  exact same _ (Nat.mul_pos pk py) e

#print axioms reduced
#print axioms core
end PairWindow.Fibers
