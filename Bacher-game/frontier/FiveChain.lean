import ChainPowers

/-!
Five piles in Bacher's game. All proper subsets pass in the same range as
the four-pile theorem. This leaves exactly the five-pile position to test.
-/
namespace BCert.Chain
open Magnify
variable {d x c : ℕ}

theorem twoGood (pd : 0<d) (px : 0<x) (hx : x%2=0) (pc : 0<c) :
    Good (members [4*c*d*x,2*d*x,d*x,d]) := by
  rw [show 4*c*d*x=d*x*2*(2*c) by ring,show 2*d*x=d*x*2 by ring]
  apply proper_chain_scaled pd px (by decide) (by omega) hx (by decide) (by omega)
  intro L law
  rw [show x*2*(2*c)=4*c*x by ring,show x*2=2*x by omega]
  exact ratioTwo law px hx pc

private theorem inheritGood {U S : Set ℕ} (good : Good S) (sub : U ⊆ S) : Good U :=
  fun L law V ne inc => good L law V ne (fun _ hz => sub (inc hz))

private theorem all_but_one {p q r s t : ℕ} {U : Set ℕ}
    (g0 : Good (members [q,r,s,t]))
    (g1 : Good (members [p,r,s,t]))
    (g2 : Good (members [p,q,s,t]))
    (g3 : Good (members [p,q,r,t]))
    (g4 : Good (members [p,q,r,s]))
    (inc : U ⊂ members [p,q,r,s,t]) : Good U := by
  by_contra fail
  have h0 : p ∈ U := by
    by_contra miss
    refine fail (inheritGood g0 ?_)
    intro v hv
    have bound : v ∈ [p,q,r,s,t] := inc.1 hv
    change v ∈ [q,r,s,t]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bound ⊢
    have neq : v ≠ p := fun eq => miss (eq ▸ hv)
    tauto
  have h1 : q ∈ U := by
    by_contra miss
    refine fail (inheritGood g1 ?_)
    intro v hv
    have bound : v ∈ [p,q,r,s,t] := inc.1 hv
    change v ∈ [p,r,s,t]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bound ⊢
    have neq : v ≠ q := fun eq => miss (eq ▸ hv)
    tauto
  have h2 : r ∈ U := by
    by_contra miss
    refine fail (inheritGood g2 ?_)
    intro v hv
    have bound : v ∈ [p,q,r,s,t] := inc.1 hv
    change v ∈ [p,q,s,t]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bound ⊢
    have neq : v ≠ r := fun eq => miss (eq ▸ hv)
    tauto
  have h3 : s ∈ U := by
    by_contra miss
    refine fail (inheritGood g3 ?_)
    intro v hv
    have bound : v ∈ [p,q,r,s,t] := inc.1 hv
    change v ∈ [p,q,r,t]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bound ⊢
    have neq : v ≠ s := fun eq => miss (eq ▸ hv)
    tauto
  have h4 : t ∈ U := by
    by_contra miss
    refine fail (inheritGood g4 ?_)
    intro v hv
    have bound : v ∈ [p,q,r,s,t] := inc.1 hv
    change v ∈ [p,q,r,s]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bound ⊢
    have neq : v ≠ t := fun eq => miss (eq ▸ hv)
    tauto
  apply inc.2
  intro v hv
  change v ∈ [p,q,r,s,t] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem fiveProper (pd : 0<d) (pc : 0<c) (hx : x%2=0)
    (cap : Within x (8*c)) {U : Set ℕ}
    (inc : U ⊂ members [8*c*d*x,4*d*x,2*d*x,d*x,d]) : Good U := by
  have px := cap.positive (by omega)
  refine all_but_one ?_ ?_ (ratioFourWithin pd pc hx cap) ?_ ?_ inc
  · rw [show 4*d*x=4*1*d*x by ring]
    exact twoGood pd px hx (by decide : 0<1)
  · rw [show 8*c*d*x=4*(2*c)*d*x by ring]
    exact twoGood pd px hx (by omega : 0<2*c)
  · rw [show 8*c*d*x=4*c*d*(2*x) by ring, show 4*d*x=2*d*(2*x) by ring,
      show 2*d*x=d*(2*x) by ring]
    exact twoGood pd (by omega) (by omega) pc
  · rw [show 8*c*d*x=4*c*(d*x)*2 by ring,show 4*d*x=2*(d*x)*2 by ring,
      show 2*d*x=d*x*2 by ring]
    exact twoGood (Nat.mul_pos pd px) (by decide : 0<2) (by decide) pc

theorem fivePower (e : ℕ) :
    ∃ X : ℕ, ∀ {x c d : ℕ}, X ≤ x → x%2=0 → 0<c → c≤x^e → 0<d →
      ∀ {U : Set ℕ}, U ⊂ members [8*c*d*x,4*d*x,2*d*x,d*x,d] → Good U := by
  obtain ⟨X,big,cap⟩ := withinPower (e+1)
  refine ⟨X,?_⟩
  intro x c d large ex pc upper pd U inc
  have fits : 8*c ≤ x^(e+1) := by
    rw [pow_succ,Nat.mul_comm (x^e)]
    exact Nat.mul_le_mul (by omega) upper
  exact fiveProper pd pc ex ((cap x large).lower fits) inc

#print axioms twoGood
#print axioms fiveProper
#print axioms fivePower
end BCert.Chain
