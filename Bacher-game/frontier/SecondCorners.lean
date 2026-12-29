import SecondGeometry

/-! The two types of odd-pair updates, and the exact diagonal. -/
namespace BCert.Row12.SecondStrip
open Triangle
variable {L : Set Pos} {N q i a z : ℕ}

theorem low (law : IsPSet L) (big : 1000 ≤ N) (h : area 1 a z = true) :
    (cells L N).D 1 a z ↔ ¬(cells L N).D 1 (a+1) z ∧
      ¬(cells L N).D 1 a (z-1) ∧ ¬(cells L N).H 1 a z ∧
      ¬(cells L N).smallH (a+z-40) a := by
  obtain ⟨hi,hj,w,_⟩ := frame big h
  have r := edgeD law hi hj
  rw [show N-a-1=N-(a+1) by omega,show 1*N+z-40-1=1*N+(z-1)-40 by omega,
      show 1*N+z-40-(N-a)=a+z-40 by omega] at r
  exact r

theorem high (law : IsPSet L) (big : 1000 ≤ N) (h : area 3 a z = true) :
    (cells L N).D 3 a z ↔ ¬(cells L N).D 3 (a+1) z ∧
      ¬(cells L N).D 3 a (z-1) ∧ ¬(cells L N).H 3 a z := by
  obtain ⟨hi,hj,w,_⟩ := frame big h
  have r := stepD law hi (by omega : 2*(N-a)<3*N+z-40)
  rw [show N-a-1=N-(a+1) by omega,show 3*N+z-40-1=3*N+(z-1)-40 by omega] at r
  exact r

private theorem point (big : 1000 ≤ N) (h : diag a = true) :
    4 ≤ N-a ∧ 1*N+(40-a)-40=N-a ∧ N-a-1=N-(a+1) := by
  simp only [diag,decide_eq_true_eq] at h
  omega

theorem cornerMixed (law : IsPSet L) (big : 1000 ≤ N) (h : diag a = true) :
    (cells L N).H 1 a (40-a) ↔ ¬(cells L N).D 1 (a+1) (40-a) ∧
    ¬(cells L N).H 1 (a+1) (40-a) ∧ ¬(cells L N).E 1 a (40-a) := by
  obtain ⟨hi,eq,sub⟩ := point big h
  have west := beforeH law (by omega : 0<N-a) (by omega : N-a-1<N-a)
  have e := bandH law (by omega : 2 ≤ N-a) (Nat.le_refl _) (by omega)
  rw [iff_false_intro west,not_false_eq_true,true_and,sub] at e
  simp only [cells,eq]
  exact e

theorem corners (law : IsPSet L) (big : 1000 ≤ N) (al : modulus ∣ N) :
    Rules (cells L N) := by
  have m : N%4=0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4 ∣ modulus) al)
  refine ⟨fun _ _ h => signed (supply law big al h).1,
    fun _ _ h => signed (supply law big al h).2,?_,?_,?_,
    fun _ t h => three (cornerMixed law big h) t,?_,
    fun _ _ _ t h => four (normal law big h) t,
    fun _ _ _ t h => four (oddGate law big h) t,
    fun _ _ _ h => evenGate law big h,
    fun _ _ t h => four (low law big h) t,fun _ _ t h => three (high law big h) t⟩
  · intro a h
    have u := point big h
    apply signed
    simp only [cells,u.2.1,diagonal law (by omega : 2 ≤ N-a),beq_iff_eq]
    omega
  · intro a h e
    simp only [boundary,decide_eq_true_eq] at h
    apply e
    have hit := steady law (by omega : 4 ≤ N-(a-1)) (by omega)
    rw [show N-(a-1)-1=N-a by omega,show N-(a-1)=1*N+(41-a)-40 by omega] at hit
    exact hit
  · intro a h
    obtain ⟨hi,eq,sub⟩ := point big h
    simp only [cells,eq]
    intro e g
    have k := ((cornerE law (by omega : 2 ≤ N-a)).mp g).2
    rw [sub] at k
    exact k e
  intro a t h
  obtain ⟨hi,eq,sub⟩ := point big h
  have e := cornerD law (by omega : 2 ≤ N-a)
  rw [sub] at e
  simp only [cells,eq]
  exact two e t

#print axioms low
#print axioms high
#print axioms cornerMixed
#print axioms corners

end BCert.Row12.SecondStrip
