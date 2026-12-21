import Mathlib.Data.Fintype.BigOperators
import AllSeeds
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/- A period bound depending on the width and the external period only.
   The proof compares windows with the same external phase. -/
namespace BCert.Uniform

/-- Every positive cycle length on at most 2^B states divides this number. -/
def scale (B : ℕ) := (Finset.range (2^B)).lcm (fun n => n+1)

theorem pos_scale (B : ℕ) : 0 < scale B := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun x _ => by omega)

theorem factor {B n : ℕ} (pos : 0<n) (small : n≤2^B) : n ∣ scale B := by
  have h := Finset.dvd_lcm (s:=Finset.range (2^B))
    (f:=fun i => i+1) (Finset.mem_range.mpr (show n-1<2^B by omega))
  rw [Nat.sub_add_cancel pos] at h
  exact h

def cycle (B h : ℕ) := (scale B)^h
def onset (B : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => onset B h + cycle B h * 2^B

theorem pos_cycle (B h : ℕ) : 0 < cycle B h := Nat.pow_pos (pos_scale _)
theorem pos_onset (B h : ℕ) : 0 < onset B h := by
  induction h with
  | zero => exact Nat.zero_lt_one
  | succ h ih => rw [onset];omega

theorem memory {P G : ℕ → Prop} {B N p : ℕ} (c : List ℕ)
    (init : 0<N)
    (small : ∀ a ∈ c, 0<a ∧ a≤B)
    (rule : ∀ x>B, P x ↔ G x ∧ ∀ a ∈ c, ¬P (x-a))
    (clock : ∀ x≥N, G (x+p) ↔ G x) (x : ℕ) (hx : N+p*2^B≤x) :
    P (x+p*scale B) ↔ P x := by
  classical
  let state : Fin (2^B+1) → Fin B → Bool :=
    fun i j => decide (P (N+p*i.val+j.val))
  obtain ⟨i,j,ne,E⟩ := Fintype.exists_ne_map_eq_of_card_lt state (by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
    omega)
  obtain ⟨i,j,lt,eq⟩ : ∃ i j : Fin (2^B+1), i.val<j.val ∧ state i = state j := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,E⟩
    · exact ⟨j,i,h,E.symm⟩
  let base := N+p*i.val
  let step := p*(j.val-i.val)
  have join : base+step=N+p*j.val := by
    unfold base step
    rw [Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le lt.le]
  have shift (t : ℕ) (ht : base≤t) : P (t+step) ↔ P t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases low : t < base+B
      · have H := congrFun eq (⟨t-base,by omega⟩ : Fin B)
        change decide (P (base+(t-base))) = decide (P (N+p*j.val+(t-base))) at H
        rw [←join,show base+(t-base)=t by omega,show base+step+(t-base)=t+step by omega] at H
        exact ⟨fun a => of_decide_eq_true (H.trans (decide_eq_true a)),
          fun a => of_decide_eq_true (H.symm.trans (decide_eq_true a))⟩
      · have b : N ≤ base := Nat.le_add_right _ _
        rw [rule _ (by omega), rule t (by omega)]
        refine and_congr (repeatPeriod clock t (by omega) (j.val-i.val)) ?_
        refine forall_congr' fun a => forall_congr' fun ha => ?_
        obtain ⟨pa,ba⟩ := small a ha
        rw [show t+step-a=t-a+step by omega,ih _ (by omega) (by omega)]
  have b : base ≤ x := by
    have u := Nat.mul_le_mul_left p (show i.val≤2^B by omega)
    unfold base
    omega
  obtain ⟨k,hk⟩ := factor (B:=B) (n:=j.val-i.val) (by omega) (by omega)
  rw [hk,← Nat.mul_assoc]
  exact repeatPeriod shift x b k

#print axioms memory
end BCert.Uniform
