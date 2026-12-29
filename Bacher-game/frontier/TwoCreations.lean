import LeftGame
import HollowSum

/-! An alternating final prescription on the left now needs two
different last creations in the same row. -/
namespace BCert.Row12.LeftCertificate
open Travel BCert.Row12.Warm Early Progression Ends
variable {L : Set Pos} {k n r c : ℕ}

def TwoCreations (L : Set Pos) (k : ℕ) : Prop :=
  ∃ n r u s m t v y,
    ChangeWitness L k 3 n r u s ∧ ChangeWitness L k 7 m t v y ∧
    r < t ∧ u < v ∧ s ≠ y

theorem forced (law : IsPSet L) (align : 55440 ∣ k+1)
    (f : Hollow (Probe L 1 k) 3) (g : Hollow (Probe L 1 k) 7) : TwoCreations L k := by
  have h := Nat.le_of_dvd (show 0 < k+1 by omega) align
  have big : 5 ≤ k := by omega
  obtain ⟨a,b⟩ := separated law align
  obtain ⟨n,r,i⟩ := latest law big (by decide) (by unfold horizon;omega) a f
  obtain ⟨m,t,j⟩ := latest law big (by decide) (by unfold horizon;omega) b g
  obtain ⟨u,s,p⟩ := i.witness big
  obtain ⟨v,y,q⟩ := j.witness big
  exact ⟨n,r,u,s,m,t,v,y,p,q,p.separate q (by decide) (by omega)⟩

theorem align9 (h : Aligned k 9) : 55440 ∣ k+1 := by
  have a := h 8 (by decide) (by decide)
  have b := h 9 (by decide) (by decide)
  have c := h 5 (by decide) (by decide)
  have d := h 7 (by decide) (by decide)
  have e := h 11 (by decide) (by decide)
  have := Nat.lcm_dvd a (Nat.lcm_dvd b (Nat.lcm_dvd c (Nat.lcm_dvd d e)))
  rwa [show Nat.lcm (2*8) (Nat.lcm (2*9) (Nat.lcm (2*5)
    (Nat.lcm (2*7) (2*11))))=55440 by decide] at this

theorem twin_cost (law : IsPSet L) (h : Aligned k 9)
    (w : Twin L k 9) : TwoCreations L k := by
  apply forced law (align9 h)
  · exact ⟨(w.1 2 (by decide) (by decide)).mpr (by decide),
      fun t => (by decide : ¬(3:ℕ)%2=0) ((w.1 3 (by decide) (by decide)).mp t),
      (w.1 4 (by decide) (by decide)).mpr (by decide)⟩
  exact ⟨(w.1 6 (by decide) (by decide)).mpr (by decide),
    fun t => (by decide : ¬(7:ℕ)%2=0) ((w.1 7 (by decide) (by decide)).mp t),
    (w.1 8 (by decide) (by decide)).mpr (by decide)⟩

theorem progression_cost (law : IsPSet L) (none : ¬Family) (b : ℕ) :
    ∃ q : Course, (∀ k, q.has k → b < k ∧ 55440 ∣ k+1 ∧ TwoCreations L k) ∧
      ∀ u : ℕ, ∃ k>u, q.has k ∧ k.Prime := by
  obtain ⟨q,h,r⟩ := primeRows law none 9 b
  refine ⟨q,?_,fun u => (r u).1⟩
  intro k hk
  obtain ⟨big,al,w⟩ := h k hk
  exact ⟨by omega,align9 al,twin_cost law al w⟩

theorem family_of_missing (law : IsPSet L) (b : ℕ)
    (absent : ∀ k, b < k → k.Prime → 55440 ∣ k+1 → ¬TwoCreations L k) : Family := by
  by_contra none
  obtain ⟨q,h,r⟩ := progression_cost law none b
  obtain ⟨k,_,hk,pr⟩ := r b
  obtain ⟨big,d,p⟩ := h k hk
  exact absent k big pr d p

#print axioms forced
#print axioms align9
#print axioms twin_cost
#print axioms progression_cost
#print axioms family_of_missing

end BCert.Row12.LeftCertificate
