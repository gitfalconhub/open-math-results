import DilationTest
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic

/- Consequences of the common normalized period for Bacher's game.
   The modulus Q can share prime factors with the dilation d. -/
namespace BCert.Uniform

variable {B h Q d n m r : ℕ} {s : List ℕ}

private theorem coprime_factorial {W : ℕ}
    (large : ∀ p : ℕ, p.Prime → p ∣ Q → W < p) :
    Q.Coprime W.factorial := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Nat.factorial_succ]
    refine Nat.Coprime.mul_right ?_ (ih fun p hp hq => Nat.lt_of_succ_lt (large p hp hq))
    apply Nat.coprime_of_dvd
    intro p hp hq hw
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos W) hw)) (large p hp hq)

/-- No prime exceeding the normalized memory state count divides the common cycle. -/
theorem coprime_cycle (h : ℕ)
    (large : ∀ p : ℕ, p.Prime → p ∣ Q → 2^B < p) :
    (cycle B h).Coprime Q := by
  have u : scale B ∣ (2^B : ℕ).factorial := by
    apply Finset.lcm_dvd
    intro i hi
    exact Nat.dvd_factorial (Nat.succ_pos _) (Finset.mem_range.mp hi)
  exact (Nat.Coprime.of_dvd_left u (coprime_factorial large).symm).pow_left h

private theorem crt_window {P : ℕ} (pos : 0<P) (hq : 0<Q) (cop : P.Coprime Q)
    (t n a : ℕ) :
    ∃ m, t ≤ m ∧ m < t+P*Q ∧ m ≡ n [MOD P] ∧ m ≡ a [MOD Q] := by
  obtain ⟨z,hz,ha⟩ := Nat.chineseRemainder cop n a
  let w := P*Q
  have hw : 0 < w := Nat.mul_pos pos hq
  let y := z+w*t
  have hy : t ≤ y := by
    have H := Nat.mul_le_mul_right t (show 1 ≤ w from hw)
    rw [Nat.one_mul] at H
    exact le_trans H (Nat.le_add_left _ _)
  let b := t+(y-t)%w
  have e : b+w*((y-t)/w)=y := by
    unfold b
    rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le hy]
  have mb : b ≡ y [MOD w] := by
    conv_rhs => rw [← e]
    exact (Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl).symm
  have mz : b ≡ z [MOD P*Q] := mb.trans (Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl)
  exact ⟨b, Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hw) _,
    (mz.of_mul_right _).trans hz, (mz.of_mul_left _).trans ha⟩

private theorem transfer (hs : Narrow B s) (height : (↑s : Pos).sum ≤ h)
    (nd : s.Nodup) (hd : 0<d) (hn : start B h ≤ n) (hm : n ≤ m)
    (same : m ≡ n [MOD cycle B h]) :
    Test s d (d*m+r) ↔ Test s d (d*n+r) := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hm).mp same.symm
  have hx : d*start B h ≤ d*n+r :=
    le_trans (Nat.mul_le_mul_left d hn) (Nat.le_add_right _ _)
  have eq : n+cycle B h*k=m := by rw [←hk, Nat.add_sub_of_le hm]
  rw [←eq,Nat.mul_add,←Nat.mul_assoc, Nat.add_right_comm]
  exact stable hs height nd hd hx k

/-- One successful quotient supplies the prescribed residue in every full block
    of Q times the normalized period above the threshold. -/
theorem prescribe_window (hs : Narrow B s) (height : (↑s : Pos).sum ≤ h)
    (nd : s.Nodup) (hd : 0<d) (hn : start B h ≤ n) (hit : Test s d (d*n+r))
    (hq : 0<Q) (large : ∀ p : ℕ, p.Prime → p ∣ Q → 2^B < p)
    (a t : ℕ) (ht : start B h ≤ t) :
    ∃ m, t ≤ m ∧ m < t+cycle B h*Q ∧ m ≡ n [MOD cycle B h] ∧
      m ≡ a [MOD Q] ∧ Test s d (d*m+r) := by
  obtain ⟨m,lo,hi,same,res⟩ :=
    crt_window (pos_cycle B h) hq (coprime_cycle h large) t n a
  refine ⟨m,lo,hi,same,res,?_⟩
  rcases le_total n m with he|he
  · exact (transfer hs height nd hd hn he same).mpr hit
  · exact (transfer hs height nd hd (le_trans ht lo) he same.symm).mp hit

/-- The offset is unchanged and the prescribed quotient can be arbitrarily large. -/
theorem prescribe (hs : Narrow B s) (height : (↑s : Pos).sum ≤ h)
    (nd : s.Nodup) (hd : 0<d) (hn : start B h ≤ n) (hit : Test s d (d*n+r))
    (hq : 0<Q) (large : ∀ p : ℕ, p.Prime → p ∣ Q → 2^B < p)
    (a K : ℕ) :
    ∃ m > K, m ≡ a [MOD Q] ∧ Test s d (d*m+r) := by
  obtain ⟨m,lo,_,_,res,ok⟩ :=
    prescribe_window hs height nd hd hn hit hq large a (max (start B h) (K+1)) (le_max_left _ _)
  exact ⟨m,le_trans (le_max_right _ _) lo,res,ok⟩

/-- Starting at an actual successful addition x, preserve its remainder modulo d
    and prescribe the quotient modulo Q at a later successful addition. -/
theorem prescribe_quotient {x : ℕ} (hs : Narrow B s) (height : (↑s : Pos).sum ≤ h)
    (nd : s.Nodup) (hd : 0<d) (hx : d*start B h ≤ x) (hit : Test s d x)
    (hq : 0<Q) (large : ∀ p : ℕ, p.Prime → p ∣ Q → 2^B < p)
    (a K : ℕ) :
    ∃ y > K, x < y ∧ y%d = x%d ∧ y/d ≡ a [MOD Q] ∧ Test s d y := by
  have hn : start B h ≤ x/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  have old : Test s d (d*(x/d)+x%d) := by rwa [Nat.div_add_mod]
  obtain ⟨m,hm,res,ok⟩ := prescribe hs height nd hd hn old hq large a (max K x)
  have big : m ≤ d*m + x%d := by
    have H := Nat.mul_le_mul_right m (show 1 ≤ d from hd)
    rw [Nat.one_mul] at H
    exact le_trans H (Nat.le_add_right _ _)
  refine ⟨d*m+x%d, by omega, by omega, ?_, ?_, ok⟩
  · rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_mod]
  · rw [Nat.add_comm,Nat.add_mul_div_left _ _ hd,
      Nat.div_eq_of_lt (Nat.mod_lt _ hd),Nat.zero_add]
    exact res

#print axioms coprime_cycle
#print axioms prescribe_window
#print axioms prescribe
#print axioms prescribe_quotient
end BCert.Uniform
