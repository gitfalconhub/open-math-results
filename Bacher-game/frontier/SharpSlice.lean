import OddGoodExamples

/- Bit-sliced proof of the bounded-memory transition. One bit per possible
   initial history. No legal moves or compatibility constraints are needed
   on those initial bits. -/
namespace BCert.SharpGrid

abbrev Stream := ℕ → Bool

structure Word where
  len : ℕ
  bits : ℕ
  deriving DecidableEq

def Word.atPos (w : Word) (n : ℕ) : Bool := w.bits.testBit (n%w.len)

def Pattern (u : Stream) (w : Word) (T : ℕ) : Prop :=
  ∃ offset, ∀ i, u (T+i) = w.atPos (offset+i)

def Law (a b : ℕ) (u v : Stream) : Prop :=
  ∀ q>b, v q = !(u q || v (q-a) || v (q-b))

variable {a b j x s : ℕ} {u v : Stream} {w : Word}

private theorem code (f : Stream) (b : ℕ) :
    ∃ x < 2^b, ∀ j < b, x.testBit j = f j := by
  induction b with
  | zero => exact ⟨0,by decide,by omega⟩
  | succ b ih =>
    obtain ⟨x,hx,bits⟩ := ih
    rw [Nat.pow_succ]
    cases e : f b with
    | false =>
      refine ⟨x,by omega,fun j hj => ?_⟩
      rcases lt_or_eq_of_le (show j ≤ b by omega) with h|rfl
      · exact bits _ h
      exact (Nat.testBit_lt_two_pow hx).trans e.symm
    | true =>
      refine ⟨2^b+x,by omega,fun j hj => ?_⟩
      rcases lt_or_eq_of_le (show j ≤ b by omega) with h|rfl
      · exact (Nat.testBit_two_pow_add_gt h x).trans (bits _ h)
      rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hx,e]
      rfl

def full (b : ℕ) : ℕ := 2^(2^b)-1

/-- Bit x in column j is the j-th bit of the initial state x. -/
def column : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b+1, j => if j=b then full b <<< (2^b)
      else column b j ||| (column b j <<< (2^b))

theorem col_bit (hj : j < b) (x : ℕ) :
    (column b j).testBit x = (decide (x < 2^b) && x.testBit j) := by
  induction b generalizing x with
  | zero => omega
  | succ b ih =>
    rw [column,Nat.pow_succ]
    by_cases eq : j=b
    · subst j
      rw [if_pos rfl,Nat.testBit_shiftLeft]
      by_cases hx : x < 2^b
      · simp [Nat.testBit_lt_two_pow hx,show ¬2^b ≤ x by omega]
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hx)
      rw [Nat.testBit_two_pow_add_eq]
      by_cases zlt : z < 2^b
      · simp [full,zlt,Nat.testBit_lt_two_pow zlt,show 2^b+z < 2^b*2 by omega]
      simp [full,zlt,show ¬2^b+z < 2^b*2 by omega]
    have lower : j < b := by omega
    rw [if_neg eq,Nat.testBit_or,Nat.testBit_shiftLeft,ih lower,ih lower]
    by_cases hx : x < 2^b
    · simp [hx,show x < 2^b*2 by omega,show ¬2^b ≤ x by omega]
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hx)
    rw [Nat.testBit_two_pow_add_gt lower]
    simp [show 2^b+z < 2^b*2 ↔ z < 2^b by omega]

/-- Columns at time t, with the most recent bit in column zero. -/
def planes (a b : ℕ) (w : Word) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (column b)
    (fun t old j => if j=0 then
      (if w.atPos t then 0 else full b ^^^ (old (a-1) ||| old (b-1)))
      else old (j-1))

theorem realize (pa : 0 < a) (ab : a ≤ b) (law : Law a b u v)
    (hs : b < s) (phase : ∀ t, u (s+t) = w.atPos t) :
    ∃ x < 2^b, ∀ t j, j < b →
      (planes a b w t j).testBit x = v (s+t-1-j) := by
  obtain ⟨x,hx,bits⟩ := code (fun j => v (s-1-j)) b
  refine ⟨x,hx,?_⟩
  intro t
  induction t with
  | zero =>
    intro j hj
    change (column b j).testBit x = v (s-1-j)
    rw [col_bit hj,decide_eq_true hx,Bool.true_and,bits _ hj]
  | succ t ih =>
    intro j hj
    cases j with
    | zero =>
      change (if w.atPos t then 0 else
        full b ^^^ (planes a b w t (a-1) ||| planes a b w t (b-1))).testBit x = _
      rw [show s+t.succ-1-0=s+t by omega,law _ (by omega),phase]
      cases h : w.atPos t with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true,if_false,Nat.testBit_xor,Nat.testBit_or,
          ih (a-1) (by omega),ih (b-1) (by omega),full,Nat.testBit_two_pow_sub_one,
          decide_eq_true hx,show s+t-1-(a-1)=s+t-a by omega,
          show s+t-1-(b-1)=s+t-b by omega]
        cases v (s+t-a) <;> cases v (s+t-b) <;> rfl
    | succ j =>
      change (planes a b w t j).testBit x = _
      rw [ih _ (by omega),show s+t.succ-1-j.succ=s+t-1-j by omega]

#print axioms realize
end BCert.SharpGrid
