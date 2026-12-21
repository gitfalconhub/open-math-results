import BacherTriple

open Multiset OMA.S_mo_401753
namespace BacherTriple

private theorem dyadic_step {i j : ℕ} (h : i < j) :
    ∃u : ℕ, 0 < u ∧ u%2=0 ∧ 2^j = 2^i*u := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
  refine ⟨2^(k+1),by positivity,by simp [pow_succ],?_⟩
  rw [← pow_add]; congr 1; omega

private theorem pair_in_order {L : Set M} (law : IsPSet L) {i j : ℕ} (h : i < j) :
    du (2^i) (2^j) ∈ L := by
  obtain ⟨u,hu,eu,he⟩ := dyadic_step h
  rw [he]; exact even_ratio_pair law (by positivity) hu eu

private theorem triple_in_order {L : Set M} (law : IsPSet L) {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    tri (2^i) (2^j) (2^k) ∈ L := by
  obtain ⟨u,hu,eu,he⟩ := dyadic_step hij
  obtain ⟨v,hv,ev,hf⟩ := dyadic_step hjk
  rw [hf,he]; exact even_quotient_chain_triple law (by positivity) hu hv eu ev

private theorem triple_any_order {L : Set M} (law : IsPSet L) {i j k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    tri (2^i) (2^j) (2^k) ∈ L := by
  have sort3 : (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
      (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) := by omega
  rcases sort3 with ⟨h,g⟩|⟨h,g⟩|⟨h,g⟩|⟨h,g⟩|⟨h,g⟩|⟨h,g⟩ <;>
    simpa [tri,←singleton_add,add_assoc,add_comm,add_left_comm] using triple_in_order law h g

/-- Bacher's assertion, restricted to every nonempty finite subset having at most three elements. -/
theorem original_up_to_three :
    ∃ S : Set ℕ, S.Infinite ∧ (∀ x ∈ S, 0<x) ∧
      ∀ L : Set (Multiset ℕ), IsPSet L →
        ∀ T : Finset ℕ, T.Nonempty → T.card≤3 → (T : Set ℕ) ⊆ S → T.val ∈ L := by
  refine ⟨Set.range (fun i : ℕ => (2:ℕ)^i),
    Set.infinite_range_of_injective (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩; positivity
  · intro L law T hT card subset
    have hp := Finset.card_pos.mpr hT
    have hc : T.card=1 ∨ T.card=2 ∨ T.card=3 := by omega
    rcases hc with H|H|H
    · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp H
      apply (law _).2
      rintro q ⟨u,v,h,_,_,_⟩
      have absurd := card_le_card h
      simp at absurd
    · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp H
      obtain ⟨i,rfl⟩ := subset (show a∈({a,b}:Finset ℕ) by simp)
      obtain ⟨j,rfl⟩ := subset (show b∈({2^i,b}:Finset ℕ) by simp)
      rw [Finset.insert_val_of_notMem (by simpa using hab),Finset.singleton_val]
      change du (2^i) (2^j) ∈ L
      have ij : i≠j := by rintro rfl; exact hab rfl
      rcases lt_or_gt_of_ne ij with hij|hji
      · exact pair_in_order law hij
      · simpa [du,←singleton_add,add_comm] using pair_in_order law hji
    · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp H
      obtain ⟨i,rfl⟩ := subset (show a∈({a,b,c}:Finset ℕ) by simp)
      obtain ⟨j,rfl⟩ := subset (show b∈({2^i,b,c}:Finset ℕ) by simp)
      obtain ⟨k,rfl⟩ := subset (show c∈({2^i,2^j,c}:Finset ℕ) by simp)
      rw [Finset.insert_val_of_notMem (by simp [hab,hac]),
        Finset.insert_val_of_notMem (by simpa using hbc),Finset.singleton_val]
      apply triple_any_order law
      · rintro rfl; exact hab rfl
      · rintro rfl; exact hac rfl
      · rintro rfl; exact hbc rfl

#print axioms original_up_to_three

end BacherTriple
