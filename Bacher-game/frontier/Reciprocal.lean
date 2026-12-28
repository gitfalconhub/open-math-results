import Cascade

/-! Exact forward differences of the reciprocal, with decreasing sign. -/
namespace BCert.Chain.Poly

def rack (x h : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => rack x h r * (x+r*h)

private theorem tail (x h r : ℕ) :
    rack x h (r+1) = x * rack (x+h) h r := by
  induction r with
  | zero => simp [rack]
  | succ r ih =>
    rw [rack,ih,rack]
    rw [show x+(r+1)*h=x+h+r*h by ring, Nat.mul_assoc]

theorem bounds {x h l u r : ℕ} (lo : l ≤ x) (hi : x+r*h ≤ u) :
    l^r ≤ rack x h r ∧ rack x h r ≤ u^r := by
  induction r with
  | zero => simp [rack]
  | succ r ih =>
    rw [Nat.succ_mul] at hi
    obtain ⟨low,high⟩ := ih (by omega)
    rw [rack,pow_succ,pow_succ]
    exact ⟨Nat.mul_le_mul low (by omega), Nat.mul_le_mul high (by omega)⟩

theorem positive {x : ℕ} (px : 0 < x) (h r : ℕ) : 0 < rack x h r :=
  lt_of_lt_of_le (pow_pos px r) (bounds (h:=h) le_rfl le_rfl).1

def sampled (C x h i : ℕ) : ℚ := (C : ℚ) / ↑(x+i*h)

theorem differences {C x h : ℕ} (px : 0 < x) (r i : ℕ) :
    jets (sampled C x h) r i =
    (C * r.factorial * h^r : ℕ) / (rack (x+i*h) h (r+1) : ℚ) := by
  induction r generalizing i with
  | zero => simp [jets,sampled,rack]
  | succ r ih =>
    rw [jets,ih,ih]
    rw [Nat.succ_mul i,←Nat.add_assoc x]
    set y := x+i*h with hy
    have py : 0 < y := by omega
    have p₀ : (0:ℚ) < rack y h (r+1) := by exact_mod_cast positive py h (r+1)
    have p₁ : (0:ℚ) < rack (y+h) h (r+1) := by
      exact_mod_cast positive (by omega : 0 < y+h) h (r+1)
    have p₂ : (0:ℚ) < rack y h (r+1+1) := by exact_mod_cast positive py h (r+1+1)
    have d₀ : (rack y h (r+1+1) : ℚ) =
        (rack y h (r+1) : ℚ) * ↑(y+(r+1)*h) := by rw [rack,Nat.cast_mul]
    have d₁ : (rack y h (r+1+1) : ℚ) = (y : ℚ) * (rack (y+h) h (r+1) : ℚ) := by
      exact_mod_cast tail y h (r+1)
    apply (eq_div_iff p₂.ne').mpr
    rw [sub_mul]
    conv_lhs =>
      lhs
      rhs
      rw [d₀]
    conv_lhs =>
      rhs
      rhs
      rw [d₁,mul_comm (y : ℚ)]
    rw [←mul_assoc,div_mul_cancel₀ _ p₀.ne',←mul_assoc,div_mul_cancel₀ _ p₁.ne']
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    ring

theorem even_of_reach {C q : ℕ} (pq : 0 < q) {m : ℤ}
    (lo : 2*(m : ℚ) ≤ (C : ℚ)/q) (hi : (C : ℚ)/q < 2*(m : ℚ)+1) :
    (C/q)%2=0 := by
  have q0 : (0:ℚ) < q := by exact_mod_cast pq
  have low : ((C/q : ℕ) : ℚ) ≤ (C : ℚ)/q := by
    apply (le_div_iff₀ q0).mpr
    exact_mod_cast Nat.div_mul_le_self _ _
  have high : (C : ℚ)/q < ((C/q : ℕ) : ℚ)+1 := by
    apply (div_lt_iff₀ q0).mpr
    rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ _ pq
  have i : (2:ℤ)*m < ↑(C/q)+1 := by
    apply (Int.cast_lt (R:=ℚ)).mp
    push_cast
    exact lt_of_le_of_lt lo high
  have j : ((C/q : ℕ) : ℤ) < 2*m+1 := by
    apply (Int.cast_lt (R:=ℚ)).mp
    push_cast
    exact lt_of_le_of_lt low hi
  omega

#print axioms differences
end BCert.Chain.Poly
