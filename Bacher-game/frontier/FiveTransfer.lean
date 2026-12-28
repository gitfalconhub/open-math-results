import SeedExamples
import FiveChain

/-!
Any good ratio-four set certifies every proper subset in a five-pile test.
The conclusion also holds for any smaller positive multiplier.
-/
namespace BCert.Chain
variable {x c d : ℕ}

private theorem fromSubset {U S : Set ℕ} (good : Good S) (sub : U ⊆ S) : Good U :=
  fun L law V ne inc => good L law V ne (fun _ hz => sub (inc hz))

private theorem byDeletion {p q r s t : ℕ} {U : Set ℕ}
    (g0 : Good (members [q,r,s,t]))
    (g1 : Good (members [p,r,s,t]))
    (g2 : Good (members [p,q,s,t]))
    (g3 : Good (members [p,q,r,t]))
    (g4 : Good (members [p,q,r,s]))
    (inc : U ⊂ members [p,q,r,s,t]) : Good U := by
  have absent : ∃ z ∈ members [p,q,r,s,t], z ∉ U := by
    by_contra! h
    exact inc.2 (fun z hz => h z hz)
  obtain ⟨z,hz,m⟩ := absent
  change z ∈ [p,q,r,s,t] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  have sub (v : ℕ) (hv : v ∈ U) : v ∈ [p,q,r,s,t] := inc.1 hv
  rcases hz with h | h | h | h | h <;> subst z
  · apply fromSubset g0
    intro v hv
    have ne : v ≠ p := fun e => m (e ▸ hv)
    change v ∈ [q,r,s,t]
    simpa [ne] using sub v hv
  · apply fromSubset g1
    intro v hv
    have ne : v ≠ q := fun e => m (e ▸ hv)
    change v ∈ [p,r,s,t]
    simpa [ne] using sub v hv
  · apply fromSubset g2
    intro v hv
    have ne : v ≠ r := fun e => m (e ▸ hv)
    change v ∈ [p,q,s,t]
    simpa [ne] using sub v hv
  · apply fromSubset g3
    intro v hv
    have ne : v ≠ s := fun e => m (e ▸ hv)
    change v ∈ [p,q,r,t]
    simpa [ne] using sub v hv
  · apply fromSubset g4
    intro v hv
    have ne : v ≠ t := fun e => m (e ▸ hv)
    change v ∈ [p,q,r,s]
    simpa [ne] using sub v hv

theorem fiveTransfer {j b : ℕ} (pd : 0 < d) (pc : 0 < c)
    (px : 0 < x) (hx : x%2=0) (pb : 0 < b) (le : c ≤ j)
    (good : Good (members [8*j*b*x,4*b*x,b*x,b])) {U : Set ℕ}
    (inc : U ⊂ members [8*c*d*x,4*d*x,2*d*x,d*x,d]) : Good U := by
  refine byDeletion ?_ ?_ (fourthDown pd pb px hx pc le good) ?_ ?_ inc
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

theorem fiveAtScales {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ 24)
    (pc : 0 < c) (pd : 0 < d) {U : Set ℕ}
    (inc : U ⊂ members [8*c*d*(6*k),4*d*(6*k),2*d*(6*k),d*(6*k),d]) : Good U :=
  fiveTransfer pd pc (by omega) (by omega) pd le_rfl
    (ScaleTests.allMultipliers lo hi pc pd) inc

#print axioms fiveTransfer
#print axioms fiveAtScales
end BCert.Chain
