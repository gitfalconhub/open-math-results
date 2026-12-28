import MagnifyPair
import ScaledTests

/-!
For Bacher's subtractive game (MO 401753), a four-term chain with
positive even successive ratios has only one test left, the full
position. The proof uses the project's even-ratio pair and triple
lemmas, based on the unit-anchor classification studied by UlteriorAI.
The game convention follows Sudharsan Rajendiran's statement.
-/

namespace BCert.Chain
open Multiset

private theorem singleton {L : Set Pos} (law : IsPSet L) (z : ℕ) :
    z ::ₘ 0 ∈ L := by
  rw [law]
  rintro _ ⟨u,v,sel,_⟩
  have small := card_le_card sel
  simp at small

private theorem pair {L : Set Pos} (law : IsPSet L) {d u : ℕ}
    (pd : 0<d) (pu : 0<u) (eu : u%2=0) : d*u ::ₘ d ::ₘ 0 ∈ L := by
  rw [cons_swap (d*u) d]
  exact BacherTriple.even_ratio_pair law pd pu eu

private theorem triple {L : Set Pos} (law : IsPSet L) {d u v : ℕ}
    (pd : 0<d) (pu : 0<u) (pv : 0<v) (eu : u%2=0) (ev : v%2=0) :
    d*u*v ::ₘ d*u ::ₘ d ::ₘ 0 ∈ L := by
  rw [cons_swap (d*u*v) (d*u),cons_swap (d*u*v) d,cons_swap (d*u) d]
  exact BacherTriple.even_quotient_chain_triple law pd pu pv eu ev

private theorem rises {d u : ℕ} (pd : 0<d) (pu : 0<u) (eu : u%2=0) :
    d < d*u := by
  simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<u) pd

/-- At any positive common scale, the full position is the only
    additional test needed for all fifteen nonempty subsets. -/
theorem chain_iff {L : Set Pos} (law : IsPSet L) {d a b c : ℕ}
    (pd : 0<d) (pa : 0<a) (pb : 0<b) (pc : 0<c)
    (ea : a%2=0) (eb : b%2=0) (ec : c%2=0) :
    Good (members [d*a*b*c,d*a*b,d*a,d]) ↔
      d*a*b*c ::ₘ d*a*b ::ₘ d*a ::ₘ d ::ₘ 0 ∈ L := by
  have pda := Nat.mul_pos pd pa
  have pdab := Nat.mul_pos pda pb
  have lt₁ := rises pd pa ea
  have lt₂ := rises pda pb eb
  have lt₃ := rises pdab pc ec
  rw [extension_tests law [d*a*b,d*a,d] (by simp;omega) (by simp;omega),
    show [d*a*b,d*a,d].sublists =
      [[],[d*a*b],[d*a],[d*a*b,d*a],[d],[d*a*b,d],[d*a,d],[d*a*b,d*a,d]] from rfl,
    Tests.three law lt₁ lt₂]
  simp only [List.forall_mem_cons]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,all,_⟩
    exact all
  intro full
  have pab := Nat.mul_pos pa pb
  have pbc := Nat.mul_pos pb pc
  have eab : a*b%2=0 := by rw [Nat.mul_mod,ea,zero_mul,Nat.zero_mod]
  have ebc : b*c%2=0 := by rw [Nat.mul_mod,eb,zero_mul,Nat.zero_mod]
  have eabc : a*b*c%2=0 := by rw [Nat.mul_mod,eab,zero_mul,Nat.zero_mod]
  refine ⟨⟨pair law pd pa ea,pair law pda pb eb,?_,triple law pd pa pb ea eb⟩,
    singleton law _,pair law pdab pc ec,?_,triple law pda pb pc eb ec,
    ?_,?_,?_,full,by simp⟩
  · rw [Nat.mul_assoc d a b]
    exact pair law pd pab eab
  · rw [Nat.mul_assoc (d*a) b c]
    exact pair law pda pbc ebc
  · rw [Nat.mul_assoc d a b,Nat.mul_assoc d (a*b) c]
    exact pair law pd (Nat.mul_pos pab pc) eabc
  · rw [Nat.mul_assoc d a b]
    exact triple law pd pab pc eab ec
  · rw [Nat.mul_assoc (d*a) b c]
    exact triple law pd pa pbc ea ebc

/-- The unscaled four-heap game suffices at every common scale. -/
theorem proper_chain_scaled {d a b c : ℕ} (pd : 0<d)
    (pa : 0<a) (pb : 0<b) (pc : 0<c)
    (ea : a%2=0) (eb : b%2=0) (ec : c%2=0)
    (full : ∀ L : Set Pos, IsPSet L → Magnify.Q L a (a*b) (a*b*c)) :
    Good (members [d*a*b*c,d*a*b,d*a,d]) := by
  obtain ⟨L,law⟩ := exists_game
  apply (chain_iff law pd pa pb pc ea eb ec).mpr
  have f := (BacherScaling.scale_iff pd law (a*b*c ::ₘ a*b ::ₘ a ::ₘ 1 ::ₘ 0)).mpr
    (full L law)
  change d*(a*b*c) ::ₘ d*(a*b) ::ₘ d*a ::ₘ d*1 ::ₘ 0 ∈ L at f
  simpa only [← Nat.mul_assoc,Nat.mul_one] using f

theorem proper_chain {a b c : ℕ} (pa : 0<a) (pb : 0<b) (pc : 0<c)
    (ea : a%2=0) (eb : b%2=0) (ec : c%2=0)
    (full : ∀ L : Set Pos, IsPSet L → Magnify.Q L a (a*b) (a*b*c)) :
    Good (members [a*b*c,a*b,a,1]) := by
  simpa only [Nat.one_mul] using
    proper_chain_scaled (by decide : 0<1) pa pb pc ea eb ec full

#print axioms chain_iff
#print axioms proper_chain_scaled
#print axioms proper_chain

end BCert.Chain
