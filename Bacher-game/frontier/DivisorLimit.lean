import FiniteSupport
import BacherTriple

/-! An exact criterion for limits of even-quotient chains. No support
restriction is needed. The all-subset version imposes tail tests on cores
of size at least three, within the same set of ordinary divisors. -/

namespace BCert.Residues
open Multiset
variable {ξ : Residues} {S : Set ℕ} {L : Set Pos} {x y z : ℕ} {f : ℕ → ℕ}

def EvenChain (f : ℕ → ℕ) : Prop := ∀ i j : ℕ, i<j → 2*f i ∣ f j

/-- At a phase with zero 2-adic component, every positive ordinary
divisor of the phase divides it with a further factor of two. -/
theorem Divides.twice (h : Divides ξ x) (ev : NullTwo ξ) (px : 0<x) :
    Divides ξ (2*x) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp d
  have pp : 0 < p^k := Nat.pow_pos hp.pos
  have c : ξ.val (2*x) % p^k = ξ.val (p^k) % p^k := ξ.compat _ _ pp (by omega) d
  have pow : Divides ξ (p^k) := by
    by_cases eq : p=2
    · subst p
      exact ev k
    have cop := ((Nat.coprime_primes hp Nat.prime_two).mpr eq).pow_left k
    exact h.restrict pp px (cop.dvd_of_dvd_mul_left d)
  exact Nat.dvd_iff_mod_eq_zero.mpr (c.trans (Nat.dvd_iff_mod_eq_zero.mp pow))

/-- Every term of a converging chain divides the phase. -/
theorem EvenChain.divides (D : EvenChain f) (pf : ∀ i, 0<f i) (lim : Tends ξ f)
    (i : ℕ) : Divides ξ (f i) := by
  obtain ⟨N,C⟩ := lim _ (pf i)
  have d : f i ∣ f (N+i+1) := dvd_trans (dvd_mul_left _ _) (D i _ (by omega))
  have c : f (N+i+1) % f i = ξ.val (f i) % f i := C _ (by omega)
  exact Nat.dvd_iff_mod_eq_zero.mpr (c.symm.trans (Nat.dvd_iff_mod_eq_zero.mp d))

theorem EvenChain.nullTwo (D : EvenChain f) (pf : ∀ i, 0<f i) (lim : Tends ξ f) :
    NullTwo ξ := by
  intro k
  have d : 2^k ∣ f k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ']
      exact dvd_trans (Nat.mul_dvd_mul_left 2 ih) (D k _ (Nat.lt_succ_self _))
  exact (D.divides pf lim k).restrict (Nat.pow_pos (by decide)) (pf k) d

theorem EvenChain.near (D : EvenChain f) (inc : StrictMono f) (pf : ∀ i, 0<f i)
    (lim : Tends ξ f) : Near ξ (fun x => x ∈ Set.range f ∧ Divides ξ x) := by
  intro m pm B
  obtain ⟨N,C⟩ := lim m pm
  exact ⟨f (N+B),lt_of_le_of_lt (Nat.le_add_left _ _) (strict_large inc pf _),
    C _ (Nat.le_add_right _ _),⟨_,rfl⟩,D.divides pf lim _⟩

/-- Select a chain inside a prescribed set, while preserving the limit. -/
theorem select_divisor_chain (ev : NullTwo ξ)
    (hS : Near ξ (fun x => x ∈ S ∧ Divides ξ x)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i ∧ f i ∈ S) ∧ Tends ξ f ∧ EvenChain f := by
  obtain ⟨f,inc,pf,lim,H⟩ := select hS (fun _ _ => True)
    (fun _ => ⟨1,0,by decide,by simp⟩)
  refine ⟨f,inc,fun i => ⟨(pf i).1,(pf i).2.1⟩,lim,?_⟩
  intro i j lt
  obtain ⟨b,prev,_,congr⟩ := H j
  have := prev i lt
  have pi := (pf i).1
  have c : f j % (2*f i) = ξ.val (2*f i) % (2*f i) :=
    congr _ (by omega) (by omega)
  have d2 : 2*f i ∣ ξ.val (2*f i) := (pf i).2.2.twice ev pi
  exact Nat.dvd_iff_mod_eq_zero.mpr (c.trans (Nat.dvd_iff_mod_eq_zero.mp d2))

/-- Complete phase criterion for even-quotient chains. -/
theorem divisor_chain_iff (ξ : Residues) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i) ∧ Tends ξ f ∧ EvenChain f) ↔
    NullTwo ξ ∧ Near ξ (Divides ξ) := by
  constructor
  · rintro ⟨f,inc,pf,lim,D⟩
    refine ⟨D.nullTwo pf lim,?_⟩
    intro m pm B
    obtain ⟨x,l,c,_,d⟩ := D.near inc pf lim m pm B
    exact ⟨x,l,c,d⟩
  rintro ⟨ev,h⟩
  have hit : Near ξ (fun x => x ∈ (Set.univ : Set ℕ) ∧ Divides ξ x) := by
    simpa [Near] using h
  obtain ⟨f,inc,pf,lim,D⟩ := select_divisor_chain ev hit
  exact ⟨f,inc,fun i => (pf i).1,lim,D⟩

namespace DivisorChains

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

theorem chain_tails {f : ℕ → ℕ} (inc : StrictMono f) (pf : ∀ i, 0<f i)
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

end DivisorChains

/-- All-subset version. The set meeting each arithmetic neighborhood
in ordinary divisors must also pass the large-core tests. -/
theorem divisor_chain_all_iff (ξ : Residues) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i) ∧ Tends ξ f ∧ EvenChain f ∧
      Good (Set.range f)) ↔
    NullTwo ξ ∧ ∃ S : Set ℕ, (∀ x ∈ S, 0<x) ∧ Near ξ (fun x => x ∈ S ∧ Divides ξ x) ∧
      TailAt ξ (fun n => 4 ≤ n) S := by
  constructor
  · rintro ⟨f,inc,pf,lim,D,G⟩
    refine ⟨D.nullTwo pf lim,Set.range f,?_,D.near inc pf lim,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact pf i
    have good : GoodAt (fun _ => True) (Set.range f) := by simpa [GoodAt,Good] using G
    exact fun L law c sub _ => lift_tail inc pf lim good L law c sub trivial
  rintro ⟨ev,S,_,hit,T⟩
  obtain ⟨f,inc,F,lim,D⟩ := select_divisor_chain ev hit
  have pf : ∀ i, 0<f i := fun i => (F i).1
  have small := DivisorChains.chain_tails inc pf lim D
  have sub : Set.range f ⊆ S := by rintro _ ⟨i,rfl⟩; exact (F i).2
  have near : Near ξ (fun x => x ∈ Set.range f) := by
    intro m pm B
    obtain ⟨x,l,c,h,_⟩ := D.near inc pf lim m pm B
    exact ⟨x,l,c,h⟩
  have pos : ∀ x ∈ Set.range f, 0<x := by rintro _ ⟨i,rfl⟩;exact pf i
  have tail : TailAt ξ (fun _ => True) (Set.range f) := by
    intro L law c hc _
    by_cases h : c.card+1 ≤ 3
    · exact small L law c hc h
    exact T L law c (hc.trans sub) (by omega)
  obtain ⟨g,ig,Fg,lg,G⟩ := thin pos near tail
  refine ⟨g,ig,fun i => pos _ (Fg i),lg,?_,by simpa [GoodAt,Good] using G⟩
  intro i j lt
  have ij := ig lt
  obtain ⟨k,ek⟩ := Fg i
  obtain ⟨l,el⟩ := Fg j
  rw [← ek,← el] at ij ⊢
  exact D k l (inc.lt_iff_lt.mp ij)

#print axioms Divides.twice
#print axioms EvenChain.divides
#print axioms EvenChain.nullTwo
#print axioms select_divisor_chain
#print axioms divisor_chain_iff
#print axioms divisor_chain_all_iff
end BCert.Residues
