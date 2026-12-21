import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Bits

/- A finite prefix and one period suffice to certify an entire row when
   its input is periodic. The first k bits may be completely arbitrary. -/
namespace BCert.Pulse

def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.bit (f 0) (pack (fun i => f (i+1)) k)

theorem pack_lt (f : ℕ → Bool) (k : ℕ) : pack f k < 2^k := by
  induction k generalizing f with
  | zero => simp [pack]
  | succ k ih => rw [pack,Nat.bit_lt_two_pow_succ_iff];exact ih _

theorem packed (f : ℕ → Bool) {k i : ℕ} (hi : i<k) : (pack f k).testBit i = f i := by
  induction k generalizing f i with
  | zero => omega
  | succ k ih =>
    rw [pack]
    cases i with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i =>
      rw [Nat.testBit_bit_succ]
      exact ih (fun j => f (j+1)) (by omega)

def read (t p w i : ℕ) : Bool :=
  w.testBit (if i<t then i else t+(i-t)%p)

def pulse (k a m : ℕ) (f : ℕ → Bool) (i : ℕ) :=
  !(m.testBit ((i+k)%a) || f (i+k-1) || f i)

def Drives (k a m : ℕ) (f : ℕ → Bool) := ∀ i, f (i+k) = pulse k a m f i

def verifies (k a m t p b w : ℕ) : Bool :=
  ((List.range k).all (fun i => read t p w i == b.testBit i)) &&
  ((List.range (t+p)).all fun i =>
    read t p w (i+k) == pulse k a m (read t p w) i)

theorem repeats {t i : ℕ} (hi : t≤i) (p w : ℕ) :
    read t p w (i+p) = read t p w i := by
  unfold read
  rw [if_neg (by omega),if_neg (by omega),Nat.sub_add_comm hi,Nat.add_mod_right]

theorem checked {k a m t p b w : ℕ} (pk : 0<k) (pp : 0<p) (d : a∣p)
    (check : verifies k a m t p b w = true) : Drives k a m (read t p w) := by
  simp only [verifies,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at check
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases lt : i<t+p
    · exact check.2 i (List.mem_range.mpr lt)
    let j := i-p
    have R : i=j+p := by unfold j;omega
    have hj : t≤j := by unfold j;omega
    have E := ih j (by omega)
    have minus : j+p+k-1=j+k-1+p := by omega
    have offset : (j+p+k)%a=(j+k)%a := by
      rw [Nat.add_right_comm]
      obtain ⟨r,u⟩ := d
      rw [u,Nat.add_mul_mod_self_left]
    unfold pulse at E ⊢
    rw [R,offset,minus,Nat.add_right_comm j p k,repeats (by omega),repeats (by omega),
      repeats (by omega)]
    exact E

theorem sound {k a m t p w : ℕ} (pk : 0<k) (pp : 0<p) (d : a∣p)
    (f : ℕ → Bool) (H : Drives k a m f)
    (check : verifies k a m t p (pack f k) w = true) :
    ∀ i, f i = read t p w i := by
  have V := checked pk pp d check
  simp only [verifies,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at check
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases lt : i<k
    · exact ((check.1 i (List.mem_range.mpr lt)).trans (packed f lt)).symm
    obtain ⟨n,E⟩ : ∃ n, i=n+k := ⟨i-k,by omega⟩
    rw [E,H n,V n]
    unfold pulse
    rw [ih (n+k-1) (by omega),ih n (by omega)]

structure Code5 where
  word : ℕ
  shift : ℕ
  mask : ℕ

def bases : List ℕ := [1285,4681,5397,21845]

def valid5 (m b : ℕ) (u : Code5) : Bool :=
  verifies 5 8 m 32 16 b u.word && decide (u.shift<16) && decide (u.mask ∈ bases) &&
    (List.range 16).all fun i => read 32 16 u.word (32+u.shift+i) == u.mask.testBit i

#print axioms sound
end BCert.Pulse
