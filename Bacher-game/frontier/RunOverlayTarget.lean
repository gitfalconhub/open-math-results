import RunOverlayGame
import PartnerCount
import PathCover

/-! The two ordinary readings alone give a finite good-set test and
a sufficient asymptotic condition for the two-addition family. -/
namespace BCert.Row12.Horizon
open Classical Progression UnitRows UnitRows.Variation Finset
variable {L : Set Pos} {k : ℕ}

theorem listEdges (u : ℕ → Prop) (a n : ℕ) :
    walk (bit (u a)) ((List.range' (a+1) n).map fun r => bit (u r)) =
      Ends.edges u a (a+n) := by
  induction n generalizing a with
  | zero => simp [walk,Ends.edges]
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,walk,ih,show a+(n+1)=a+1+n by omega]
    have e : Ico a (a+1+n) = insert a (Ico (a+1) (a+1+n)) := by
      ext r
      simp only [mem_insert,mem_Ico]
      omega
    rw [Ends.edges,Ends.edges,e,filter_insert]
    by_cases p : u a <;> by_cases q : u (a+1) <;>
      simp [cost,bit,p,q,Nat.add_comm]

theorem actualEdges (law : IsPSet L) (hk : 12 ≤ k) :
    actual L k = Ends.edges (Ends.atHeap L k) 1 (k-1) := by
  rw [actual,sites,show k-1=k-2+1 by omega,List.range'_succ,List.map_cons,
    first,listEdges,show 1+(k-2)=k-2+1 by omega]
  unfold Ends.edges
  congr 1
  apply filter_congr
  intro r h
  have hr := (mem_Ico.mp h).1
  rw [Ends.atHeap,Ends.atHeap,Early.fast_probe law (by omega) hr,
    Early.fast_probe law (by omega) (by omega)]

theorem priceBound (law : IsPSet L) (hk : 12 ≤ k) :
    actual L k ≤ twoWord L k := by
  rw [actualEdges law hk]
  exact (compare_exact law hk).1.trans_eq (compare_exact law hk).2

theorem companions (law : IsPSet L) (hk : 12 ≤ k) (odd : k%2=1) :
    ∃ R : List ℕ, R.Nodup ∧ required L k ≤ twoWord L k + 2*R.length ∧
      ∀ i ∈ R, 0 < i ∧ i < 2*k ∧ i%2=1 ∧ i.Coprime k ∧
        Good (members [4*spot 1 k i,4*k,2,1]) := by
  obtain ⟨R,nd,count,good⟩ := many law odd
  exact ⟨R,nd,count.trans (Nat.add_le_add_right (priceBound law hk) _),good⟩

theorem courses (law : IsPSet L)
    (small : ∀ t : Course, ∃ k, t.has k ∧ 12 ≤ k ∧ twoWord L k < required L k) :
    Family := by
  apply classes law
  intro s
  obtain ⟨k,h,hk,c⟩ := small s
  exact ⟨k,h,lt_of_le_of_lt (priceBound law hk) c⟩

theorem powers (law : IsPSet L) (c M : ℕ)
    (small : ∀ p, c < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ u, 0 < u ∧ let k := p^(m*u+1);
        12 ≤ k ∧ (3*M+1)*twoWord L k < M*(k-2)) : Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := Powers.nearThird law none 2 M c
  obtain ⟨u,hu,hk,win⟩ := small p g hp o m hm
  let k := p^(m*u+1)
  have wide : k ≤ (k-2)^2 := by
    have h := Nat.mul_le_mul_right (k-2) (show 2 ≤ k-2 by omega)
    rw [sq]
    omega
  have x := bs u hu 1 (k-2) (by omega) (by omega) wide
  rw [show 1+(k-2)=k-1 by omega,←actualEdges law hk] at x
  exact (not_lt.mpr (le_trans x (Nat.mul_le_mul_left (3*M+1) (priceBound law hk)))) win

#print axioms listEdges
#print axioms actualEdges
#print axioms priceBound
#print axioms companions
#print axioms courses
#print axioms powers
end BCert.Row12.Horizon
