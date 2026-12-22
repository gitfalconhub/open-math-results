import FiniteSupport
import BacherTriple

/-! Finite support reduces the all-arity question to cores of size at
least three. The three-heap input is the existing even quotient theorem
of BacherTriple, proved for the catalogue game. -/

namespace BCert.Residues
open Multiset
variable {ξ : Residues} {S : Set ℕ} {L : Set Pos} {x y z : ℕ}

/-- At a finite support phase with vanishing 2-adic component, any
accumulating set contains an even-quotient chain tending to that phase. -/
theorem select_chain (hf : ξ.support.Finite) (ev : NullTwo ξ)
    (hS : Near ξ (fun x => x ∈ S)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i ∧ f i ∈ S) ∧ Tends ξ f ∧
      ∀ i j : ℕ, i<j → 2*f i ∣ f j := by
  have stable := stable_and (stable_divides hf) (stable_pair_sign hf)
  obtain ⟨f,inc,pf,lim,H⟩ := select hS (fun _ x =>
    (0<x ∧ Divides ξ x) ∧ (PairHit ξ x ↔ NullTwo ξ)) (fun _ => stable)
  refine ⟨f,inc,pf,lim,?_⟩
  intro i j lt
  obtain ⟨_,_,⟨⟨p,d⟩,test⟩,_⟩ := H i
  obtain ⟨b,prev,_,congr⟩ := H j
  have := prev i lt
  have c : f j % (2*f i) = ξ.val (2*f i) % (2*f i) :=
    congr _ (by omega) (by omega)
  have d2 : 2*f i ∣ ξ.val (2*f i) := (pair_of_divides p d).mp (test.mpr ev)
  exact Nat.dvd_iff_mod_eq_zero.mpr (c.trans (Nat.dvd_iff_mod_eq_zero.mp d2))

private theorem ratio (py : 0<y) (d : 2*x ∣ y) :
    ∃ u, 0<u ∧ u%2=0 ∧ y=x*u := by
  obtain ⟨k,rfl⟩ := d
  have pos : 0<k := by
    by_contra! non
    simp [show k=0 by omega] at py
  exact ⟨2*k,by omega,by omega,by rw [Nat.mul_comm 2,Nat.mul_assoc]⟩

private theorem two (law : IsPSet L) (px : 0<x) (py : 0<y) (d : 2*x ∣ y) :
    y ::ₘ x ::ₘ 0 ∈ L := by
  obtain ⟨u,pu,eu,rfl⟩ := ratio py d
  rw [cons_swap]
  exact BacherTriple.even_ratio_pair law px pu eu

private theorem three (law : IsPSet L) (px : 0<x) (py : 0<y) (pz : 0<z)
    (d : 2*x ∣ y) (e : 2*y ∣ z) : z ::ₘ x ::ₘ y ::ₘ 0 ∈ L := by
  obtain ⟨u,pu,eu,rfl⟩ := ratio py d
  obtain ⟨v,pv,ev,rfl⟩ := ratio pz e
  rw [cons_swap,cons_swap (x*u*v) (x*u)]
  exact BacherTriple.even_quotient_chain_triple law px pu pv eu ev

private theorem one (law : IsPSet L) (px : 0<x) : (↑[x] : Pos) ∈ L := by
  rw [law]
  intro t move
  obtain ⟨q,hq,_⟩ := (move_iff [x] (by simpa) t).mp move
  simp [children,picks] at hq

private theorem chain_tails {f : ℕ → ℕ} (inc : StrictMono f) (pf : ∀ i, 0<f i)
    (lim : Tends ξ f) (D : ∀ i j, i<j → 2*f i ∣ f j) :
    TailAt ξ (fun n => n ≤ 3) (Set.range f) := by
  intro L law c sub size m pm B
  obtain ⟨N,C⟩ := lim m pm
  let j := N+B+c.sup id
  have big := strict_large inc pf j
  have jb : B ≤ j := by unfold j; omega
  have jc : c.sup id ≤ j := by unfold j; omega
  refine ⟨f j,lt_of_le_of_lt jb big,C j (by dsimp [j];omega),?_⟩
  have H {a : ℕ} (ha : a ∈ c) : 0<a ∧ 2*a ∣ f j := by
    obtain ⟨i,rfl⟩ := sub ha
    have sm : f i ≤ c.sup id := Finset.le_sup (f:=id) ha
    exact ⟨pf i,D _ _ (inc.lt_iff_lt.mp (lt_of_le_of_lt (sm.trans jc) big))⟩
  by_cases empty : c.card=0
  · rw [Finset.card_eq_zero.mp empty]
    exact one law (pf j)
  by_cases unit : c.card=1
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp unit
    obtain ⟨pa,d⟩ := H (Finset.mem_singleton_self a)
    rw [Finset.singleton_val]
    exact two law pa (pf j) d
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp (show c.card=2 by omega)
  have ha : a ∈ ({a,b} : Finset ℕ) := by simp
  have hb : b ∈ ({a,b} : Finset ℕ) := by simp
  obtain ⟨pa,da⟩ := H ha
  obtain ⟨pb,db⟩ := H hb
  rw [Finset.insert_val_of_notMem (by simpa using ne),Finset.singleton_val]
  obtain ⟨i,rfl⟩ := sub ha
  obtain ⟨k,rfl⟩ := sub hb
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact three law pa pb (pf j) (D _ _ (inc.lt_iff_lt.mp lt)) db
  change f j ::ₘ f i ::ₘ f k ::ₘ 0 ∈ L
  rw [cons_swap (f i) (f k)]
  exact three law pb pa (pf j) (D _ _ (inc.lt_iff_lt.mp lt)) da

/-- Only cores of size at least three need to be tested in the
finite-support branch. The test is for a large extra heap in phase ξ. -/
theorem finite_support_all_iff (hf : ξ.support.Finite) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i) ∧ Tends ξ f ∧ Good (Set.range f)) ↔
    NullTwo ξ ∧ ∃ S : Set ℕ, (∀ x ∈ S, 0<x) ∧ Near ξ (fun x => x ∈ S) ∧
      TailAt ξ (fun n => 4 ≤ n) S := by
  constructor
  · intro H
    obtain ⟨S,pos,hit,T⟩ := (all_limit_iff ξ).mp H
    refine ⟨(finite_support_limit_iff hf).mp ?_,S,pos,hit,fun L law c sub _ =>
      T L law c sub trivial⟩
    obtain ⟨f,inc,pf,lim,G⟩ := H
    refine ⟨f,inc,pf,lim,?_⟩
    intro i j lt L law
    have sub : (({f i,f j} : Finset ℕ) : Set ℕ) ⊆ Set.range f := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|h
      · exact ⟨i,rfl⟩
      exact ⟨j,(Finset.mem_singleton.mp h).symm⟩
    have t := G L law _ (by simp) sub
    rw [Finset.insert_val_of_notMem (by simpa using (inc lt).ne),Finset.singleton_val] at t
    exact t
  rintro ⟨ev,S,_,hit,T⟩
  obtain ⟨f,inc,F,lim,D⟩ := select_chain hf ev hit
  have small := chain_tails inc (fun i => (F i).1) lim D
  have sub : Set.range f ⊆ S := by rintro _ ⟨i,rfl⟩; exact (F i).2
  apply (all_limit_iff ξ).mpr
  refine ⟨Set.range f,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (F i).1
  · intro m pm B
    obtain ⟨N,C⟩ := lim m pm
    exact ⟨f (N+B),lt_of_le_of_lt (Nat.le_add_left _ _) (strict_large inc (fun i => (F i).1) _),
      C _ (Nat.le_add_right _ _),⟨_,rfl⟩⟩
  intro L law c hc _
  by_cases h : c.card+1 ≤ 3
  · exact small L law c hc h
  exact T L law c (hc.trans sub) (by omega)

#print axioms select_chain
#print axioms finite_support_all_iff
end BCert.Residues
