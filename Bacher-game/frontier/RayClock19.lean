import RayWitness19
import VerifyBook

/- The two remaining rows of the (14,19) Euclidean chain. The Boolean
   checks below certify a short recurrence window, including its lagged
   prefix. All later positions follow from ordinary strong induction. -/
namespace BCert.EvenRay

open Multiset
variable {L : Set Pos} {n : ℕ}

private def rule514 (n : ℕ) : Bool :=
  mark514 n == (!decide (n%16≤4) && !mark514 (n-5) && !mark514 (n-14))

private def rule1419 (n : ℕ) : Bool :=
  mark1419 n == (!mark514 n && !mark1419 (n-14) && !mark1419 (n-19))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window514 : (List.range' 15 164).all rule514 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem window1419 : (List.range' 20 557).all rule1419 = true := by decide +kernel

private theorem cover {f : ℕ → Bool} {a b : ℕ} (le : a≤b)
    (window : (List.range' a (b+160-a)).all f = true)
    (shift : ∀ j, b≤j → f (j+160) = f j) (hn : a≤n) : f n = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < b+160
    · exact List.all_eq_true.mp window n (memRange hn (by omega))
    have e := shift (n-160) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at e
    exact e.trans (ih (n-160) (by omega) (by omega))

theorem shift514 (hn : 5≤n) : mark514 (n+160) = mark514 n := by
  unfold mark514
  rw [if_neg (by omega), if_neg (by omega), Nat.add_mod_right]

theorem shift1419 (hn : 398≤n) : mark1419 (n+160) = mark1419 n := by
  unfold mark1419
  rw [if_neg (by omega), if_neg (by omega), Nat.add_mod_right]

private theorem valid514 (hn : 15≤n) : rule514 n = true := by
  apply cover (a:=15) (b:=19) (by decide) window514 _ hn
  intro j hj
  unfold rule514
  rw [shift514 (by omega), show (j+160)%16 = j%16 by omega,
    show j+160-5=j-5+160 by omega, shift514 (by omega),
    show j+160-14=j-14+160 by omega, shift514 (by omega)]

private theorem valid1419 (hn : 20≤n) : rule1419 n = true := by
  apply cover (a:=20) (b:=417) (by decide) window1419 _ hn
  intro j hj
  unfold rule1419
  rw [shift1419 (by omega), shift514 (by omega),
    show j+160-14=j-14+160 by omega, shift1419 (by omega),
    show j+160-19=j-19+160 by omega, shift1419 (by omega)]

theorem five_fourteen (law : IsPSet L) (pn : 0<n) :
    triple L 5 14 n ↔ mark514 n = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n≤14
    · exact base514 law pn e
    have h := valid514 (n:=n) (by omega)
    simp only [rule514, beq_iff_eq] at h
    rw [options law (by decide : 0<5) (by decide : 5<14) (by omega : 14<n),
      show 14-5=9 by decide, five_nine law pn,
      ih (n-5) (by omega) (by omega), ih (n-14) (by omega) (by omega),h]
    simp [show n≠4 by omega, and_assoc]

theorem fourteen_nineteen (law : IsPSet L) (pn : 0<n) :
    triple L 14 19 n ↔ mark1419 n = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n≤19
    · exact base1419 law pn e
    have h := valid1419 (n:=n) (by omega)
    simp only [rule1419, beq_iff_eq] at h
    have sw : triple L 14 (19-14) n ↔ triple L 5 14 n := by
      change triple L 14 5 n ↔ triple L 5 14 n
      unfold triple
      rw [cons_swap 5 14]
    rw [options law (by decide : 0<14) (by decide : 14<19) (by omega : 19<n), sw, five_fourteen law pn,
      ih (n-14) (by omega) (by omega), ih (n-19) (by omega) (by omega),h]
    simp [and_assoc]

theorem clock1419 (law : IsPSet L) (hn : 398≤n) :
    triple L 14 19 (n+160) ↔ triple L 14 19 n := by
  rw [fourteen_nineteen law (by omega : 0<n+160), fourteen_nineteen law (by omega : 0<n), shift1419 hn]

theorem no28 (law : IsPSet L) (K : ℕ) :
    ∃ n>K, triple L 14 19 n ∧ ¬triple L 14 19 (n+28) := by
  refine ⟨483+160*K, by omega, ?_⟩
  rw [fourteen_nineteen law (by omega : 0<483+160*K),
    fourteen_nineteen law (by omega : 0<483+160*K+28)]
  unfold mark1419
  rw [if_neg (by omega), if_neg (by omega),
    show (483+160*K)%160=3 by omega, show (483+160*K+28)%160=31 by omega]
  decide

#print axioms five_fourteen
#print axioms fourteen_nineteen
#print axioms clock1419
#print axioms no28
end BCert.EvenRay
