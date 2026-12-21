import UniqueExtension
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

/- Eventual periodicity for the fixed-core game. See Toolbloxindex's
   fixed-pile recurrence and Yuanhongde Wang's answer to MO 401753.
   The proof here uses induction over the core sum and finite memory. -/
namespace BCert
open Multiset
def EventuallyPeriodic (P : ℕ → Prop) :=
  ∃ N p : ℕ, 0 < p ∧ ∀ x ≥ N, (P (x+p) ↔ P x)

theorem repeatPeriod {P : ℕ → Prop} {N p : ℕ}
    (h : ∀ x ≥ N, (P (x+p) ↔ P x)) (x : ℕ) (hx : N ≤ x) (n : ℕ) :
    P (x+p*n) ↔ P x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h (x+p*n) (by omega)]
    exact ih

theorem all_periodic {α : Type} (s : List α) (f : α → ℕ → Prop)
    (hs : ∀ a ∈ s, EventuallyPeriodic (f a)) :
    EventuallyPeriodic (fun x => ∀ a ∈ s, f a x) := by
  induction s with
  | nil => exact ⟨0,1,by decide,by simp⟩
  | cons a s ih =>
    obtain ⟨M,p,hp,H⟩ := hs a (by simp)
    obtain ⟨N,q,hq,G⟩ := ih (fun y hy => hs y (by simp [hy]))
    refine ⟨max M N,p*q,Nat.mul_pos hp hq,?_⟩
    intro x hx
    have h₁ := repeatPeriod H x (by omega) q
    have h₂ := repeatPeriod (P:=fun z => ∀ y ∈ s, f y z) G x (by omega) p
    rw [Nat.mul_comm q p] at h₂
    simp only [List.forall_mem_cons]
    exact and_congr h₁ h₂

theorem finite_memory (P G : ℕ → Prop) (c : List ℕ) (K : ℕ)
    (small : ∀ a ∈ c, 0 < a ∧ a ≤ K)
    (rule : ∀ x > K, P x ↔ G x ∧ ∀ a ∈ c, ¬ P (x-a))
    (hg : EventuallyPeriodic G) : EventuallyPeriodic P := by
  classical
  obtain ⟨N,p,hp,hg⟩ := hg
  let state : ℕ → Fin (K+1) → Bool := fun i j => decide (P (N+p*i+j.val))
  obtain ⟨i,j,neq,eq⟩ := Finite.exists_ne_map_eq_of_infinite state
  have collision : ∃ i j : ℕ, i < j ∧ state i = state j := by
    rcases lt_or_gt_of_ne neq with lt|lt
    · exact ⟨i,j,lt,eq⟩
    · exact ⟨j,i,lt,eq.symm⟩
  obtain ⟨i,j,lt,eq⟩ := collision
  let base := N+p*i
  let shift := p*(j-i)
  have join : base+shift = N+p*j := by
    dsimp [base,shift]
    rw [Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le lt.le]
  refine ⟨base,shift,Nat.mul_pos hp (by omega),?_⟩
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases l : x ≤ base + K
    · have he := congrFun eq (⟨x-base,by omega⟩ : Fin (K+1))
      change decide (P (base+(x-base))) = decide (P (N+p*j+(x-base))) at he
      rw [←join, show base + (x-base) = x by omega, show base+shift+(x-base)=x+shift by omega] at he
      constructor
      · intro h
        exact of_decide_eq_true (he.trans (decide_eq_true h))
      · intro h
        exact of_decide_eq_true (he.symm.trans (decide_eq_true h))
    · have nb : N ≤ base := by dsimp [base]; omega
      rw [rule _ (by omega),rule x (by omega)]
      refine and_congr (repeatPeriod hg x (by omega) (j-i)) ?_
      apply forall_congr'
      intro a
      by_cases m : a ∈ c
      · obtain ⟨ha,hk⟩ := small a m
        rw [show x+shift-a=x-a+shift by omega, ih (x-a) (by omega) (by omega)]
      · simp [m]

theorem row_periodic {L : Set Pos} (law : IsPSet L) (c : List ℕ)
    (hc : ∀ a ∈ c, 0 < a) :
    EventuallyPeriodic (fun x => (↑(x::c) : Pos) ∈ L) := by
  induction c using WellFounded.induction (measure (fun l : List ℕ => (↑l : Pos).sum)).wf with
  | h c ih =>
    let G : ℕ → Prop := fun x => ∀ q ∈ children c, (↑(x::q) : Pos) ∉ L
    have hg : EventuallyPeriodic G := by
      apply all_periodic (children c) (fun q x => (↑(x::q) : Pos) ∉ L)
      intro q m
      have hm := (move_iff c hc (↑q)).mpr ⟨q,m,rfl⟩
      obtain ⟨n,p,pos,h⟩ := ih q (decreases hm) (child_pos hc m)
      exact ⟨n,p,pos,fun x hx => not_congr (h x hx)⟩
    have small : ∀ a ∈ c, 0 < a ∧ a ≤ (↑c : Pos).sum := by
      intro a m
      have e := congrArg Multiset.sum (cons_erase (mem_coe.mpr m))
      rw [sum_cons] at e
      exact ⟨hc a m, by omega⟩
    refine finite_memory _ G c _ small ?_ hg
    intro x hx
    have big (a) (m : a ∈ c) := lt_of_le_of_lt (small a m).2 hx
    rw [law]
    constructor
    · intro h
      exact ⟨fun q m => h _ ((large_moves x c hc big (by omega) _).mpr (.inl ⟨q,m,rfl⟩)),
             fun a m => h _ ((large_moves x c hc big (by omega) _).mpr (.inr ⟨a,m,rfl⟩))⟩
    · rintro ⟨g,k⟩ t ht
      rcases (large_moves x c hc big (by omega) t).mp ht with ⟨q,m,rfl⟩|⟨a,m,rfl⟩
      · exact g q m
      · exact k a m

#print axioms row_periodic
end BCert
