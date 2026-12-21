import QuadRows
import DilationTest

/- Fresh additions to {p,pe}. For every even e, their period is a
   multiple of 2pe. Its existence and an upper bound uniform in p
   follow from the all-seed dilation theorem. -/
namespace BCert.EvenSeeds
open Multiset
open PairWindow (pair)
open Fourfold (row)
variable {L : Set Pos} {e p z : ℕ}

def Fresh (p e z : ℕ) := z ∉ [p*e,p] ∧ Good (members [z,p*e,p])

private theorem singleton (law : IsPSet L) (hz : 0<z) : (↑[z] : Pos) ∈ L := by
  rw [law]
  intro t m
  obtain ⟨q,hq,_⟩ := (move_iff [z] (by simpa) t).mp m
  simp [children,picks] at hq

private theorem start_good (law : IsPSet L) (hp : 0<p) (he : 1<e) (even : e%2=0) :
    Good (members [p*e,p]) := by
  have zero : Good (members []) := by
    intro K _ U hn sub
    obtain ⟨x,hx⟩ := hn
    have := sub hx
    simp [members] at this
  have one : Good (members [p]) := by
    rw [extension_tests law [] (by simp) (by simp)]
    exact ⟨zero,by simpa using singleton law hp⟩
  have lt : p<p*e := by simpa using Nat.mul_lt_mul_of_pos_left he hp
  rw [extension_tests law [p] (by simp) (by simp;omega)]
  refine ⟨one,?_⟩
  intro c hc
  change c ∈ [[],[p]] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · exact singleton law (by omega)
  · change pair (p*e) p ∈ L
    rw [PairWindow.swap]
    exact BacherTriple.even_ratio_pair law hp (by omega) even

theorem criterion (law : IsPSet L) (hp : 0<p) (he : 1<e) (even : e%2=0) (hz : 0<z) :
    Fresh p e z ↔ pair z p ∈ L ∧ pair z (p*e) ∈ L ∧ row L p (p*e) z := by
  have lt : p<p*e := by simpa using Nat.mul_lt_mul_of_pos_left he hp
  have nd : [p*e,p].Nodup := by simp;omega
  constructor
  · rintro ⟨new,g⟩
    have C := ((extension_tests law [p*e,p] nd new).mp g).2
    change ∀ c ∈ [[],[p*e],[p],[p*e,p]], (↑(z::c) : Pos) ∈ L at C
    exact ⟨C [p] (by simp),C [p*e] (by simp),C [p*e,p] (by simp)⟩
  · rintro ⟨A,B,C⟩
    have new : z ∉ [p*e,p] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl)
      · exact PairWindow.diag law _ (by omega) B
      · exact PairWindow.diag law _ (by omega) A
    refine ⟨new,(extension_tests law [p*e,p] nd new).mpr ⟨start_good law hp he even,?_⟩⟩
    intro t ht
    change t ∈ [[],[p*e],[p],[p*e,p]] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact singleton law hz
    · exact B
    · exact A
    · exact C

theorem all_multiples (hp : 0<p) (he : 1<e) (even : e%2=0) {k : ℕ} (hk : 0<k) :
    Fresh p e (p*e*(2*k)) := by
  obtain ⟨L,law⟩ := exists_game
  have ep := Nat.mul_pos hp (show 0<e by omega)
  have hk' : 0<2*k := by omega
  have ek := Nat.mul_pos (show 0<e by omega) hk'
  rw [criterion law hp he even (Nat.mul_pos ep hk'),PairWindow.swap,PairWindow.swap _ (p*e)]
  refine ⟨?_,BacherTriple.even_ratio_pair law ep hk' (by omega),?_⟩
  · rw [Nat.mul_assoc]
    exact BacherTriple.even_ratio_pair law hp ek (by simp [Nat.mul_mod,even])
  · have H := BacherTriple.even_quotient_chain_triple law hp (show 0<e by omega) hk' even (by omega)
    unfold BacherTriple.tri at H
    rw [cons_swap p (p*e), cons_swap p (p*e*(2*k)), cons_swap (p*e) (p*e*(2*k))] at H
    exact H

theorem divisor (hp : 0<p) (he : 1<e) (even : e%2=0) {m : ℕ}
    (period : ∃ N, ∀ z≥N, Fresh p e (z+m) ↔ Fresh p e z) : 2*(p*e) ∣ m := by
  obtain ⟨N,F⟩ := period
  obtain ⟨L,law⟩ := exists_game
  let x := p*e*(2*(N+1))
  have ep := Nat.mul_pos hp (show 0<e by omega)
  have big : N<x := by
    have h := Nat.mul_le_mul_right (2*(N+1)) (show 1≤p*e from ep)
    unfold x
    omega
  have ok : Fresh p e x := all_multiples hp he even (by omega)
  have d : 2*(p*e) ∣ x := ⟨N+1,by unfold x;ring⟩
  have H (k : ℕ) : Fresh p e (x+m*k) := by
    induction k with
    | zero => simpa using ok
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,F _ (by omega)];exact ih
  apply PairWindow.aligned law (S:={p*e}) (x:=x) (by simpa using ep) (by omega)
    (by simpa using d) _ (p*e) (by simp)
  intro k a ha
  rw [Finset.mem_singleton] at ha
  rw [ha]
  exact ((criterion law hp he even (by omega)).mp (H k)).2.1

theorem uniform (hp : 0<p) (he : 1<e)
    (hz : p*Uniform.start e (e+1) ≤ z) :
    Fresh p e (z+p*Uniform.cycle e (e+1)) ↔ Fresh p e z := by
  have big : p*e < z := lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) hp) hz
  have lt : p<p*e := by simpa using Nat.mul_lt_mul_of_pos_left he hp
  have H := Uniform.uniform_dilation (s:=[e,1]) (B:=e) (h:=e+1)
    (by intro a h; simp at h;omega)
    (by change e+(1+0)≤e+1;omega) (by simp;omega) hp hz
  simpa [Fresh,Uniform.times,show z ≠ p from by omega,
    show z ≠ p*e from by omega,show z+p*Uniform.cycle e (e+1) ≠ p from by omega,
    show z+p*Uniform.cycle e (e+1) ≠ p*e from by omega] using H

theorem four (hp : 0<p) (hz : 13*p<z) : Fresh p 4 (z+8*p) ↔ Fresh p 4 z := by
  obtain ⟨L,law⟩ := exists_game
  have A := PairWindow.shift_pair law hp (show 0<z by omega) 4
  have B := PairWindow.shift_pair law (show 0<4*p by omega) (show 0<z by omega) 1
  rw [show 2*p*4=8*p by omega] at A
  rw [show 2*(4*p)*1=8*p by omega] at B
  rw [criterion law hp (by decide) (by decide) (by omega),
    criterion law hp (by decide) (by decide) (by omega),
    show p*4=4*p by omega,A,B,Fourfold.quadruple_row law hp hz]

theorem four_period (hp : 0<p) (m : ℕ) :
    (∃ N, ∀ z ≥ N, Fresh p 4 (z+m) ↔ Fresh p 4 z) ↔ 8*p ∣ m := by
  constructor
  · intro H
    rw [show 8*p=2*(p*4) by omega]
    exact divisor hp (by decide) (by decide) H
  · rintro ⟨k,rfl⟩
    exact ⟨13*p+1,fun z hz => repeatPeriod (P:=Fresh p 4)
      (N:=13*p+1) (fun _ x => four hp x) z hz k⟩

#print axioms criterion
#print axioms all_multiples
#print axioms divisor
#print axioms uniform
#print axioms four
#print axioms four_period
end BCert.EvenSeeds
