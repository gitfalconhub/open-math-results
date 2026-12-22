import RayShape

namespace BCert.RayGap
open Multiset PairWindow RaySymbolic
variable {L : Set BCert.Pos} {S : Set ℕ} {b r x y n d : ℕ}

theorem first (law : BCert.IsPSet L) : HasSegment L 3 1 := by
  have key (z : ℕ) : RaySymbolic.sample L 3 1 z ↔ z%12=0 ∨ z%12=8 ∨ z%12=10 := by
    let m := z%12+12*(bound 6 1+1)
    have pm : 0 < m := by unfold m;omega
    have E : m ::ₘ 1 ::ₘ 6 ::ₘ (0 : BCert.Pos) = BacherTriple.tri 1 6 m := by
      rw [cons_swap m 1,cons_swap m 6]
    change m ::ₘ 1 ::ₘ 6 ::ₘ (0 : BCert.Pos) ∈ L ↔ _
    rw [E,BacherTriple.triple_outcome law (by decide : 0<6) pm]
    change (6%2=1 ∧ m%2=1) ∨ (6%2=0 ∧ m%2=0 ∧ pair 6 m ∈ L) ↔ _
    rw [pair_six law pm]
    unfold Allowed m
    omega
  refine ⟨8,0,rfl,by decide,fun j hj => ?_⟩
  unfold column
  simp only [key]
  interval_cases j <;> decide

theorem phase (law : BCert.IsPSet L) (ray : b%6=1) : HasSegment L 3 b :=
  along law (by decide) (first law) ray

set_option maxHeartbeats 800000 in
theorem odd_support {l : ℕ} (p : Segment 3 l (column L 3 b r)) (hb : b%12=1)
    (er : r%2=0) (odd : x%2=1) (yes : RaySymbolic.sample L 3 b x) :
    x%12=(r+7)%12 ∨ x%12=(r+9)%12 := by
  have transfer (i : ℕ) (null : ¬RaySymbolic.sample L 3 b (r+i*b)) : x%12≠(r+i*b)%12 := by
    intro e
    unfold RaySymbolic.sample at null yes
    change triple L 6 b (x%12+12*(bound 6 b+1)) at yes
    rw [e] at yes
    exact null yes
  have d1 := transfer 1 (p.2 0 (by decide)).2.1
  have d3 := transfer 3 (p.2 1 (by decide)).2.1
  have d5 := transfer 5 (p.2 2 (by decide)).2.1
  have d11 := transfer 11 (fun z => by
    have k := ((p.2 2 (by decide)).2.2.2).mp z
    have := p.1
    omega)
  have ar : r%12=0 ∨ r%12=2 ∨ r%12=4 ∨ r%12=6 ∨ r%12=8 ∨ r%12=10 := by omega
  rcases ar with e|e|e|e|e|e <;> omega

/-- One member 1 mod 12 prevents the classes 1 and 5 recurring together. -/
theorem no_one_five (good : Good S) (h6 : 6∈S) (bm : b∈S) (hb : b%12=1)
    (hx : x∈S) (hy : y∈S) (bx : bound 6 b≤x) (by' : bound 6 b≤y)
    (rx : x%12=1) (ry : y%12=5) : False := by
  obtain ⟨L,law⟩ := BCert.exists_game
  have ray : b%6=1 := by omega
  obtain ⟨r,l,hr,h⟩ := phase law ray
  change r%2=(b/6)%2 at hr
  have er : r%2=0 := by omega
  have big : 6+b<bound 6 b := by
    unfold bound
    have := Nat.le_mul_of_pos_left (3*6+b) (by omega : 0<b)
    omega
  have px := member law good h6 bm hx (by omega) (by omega)
  have py := member law good h6 bm hy (by omega) (by omega)
  have ox := odd_support h hb er (by omega : x%2=1) ((sample_eq law (k:=3) (by decide) ray bx (Nat.ModEq.refl x)).mpr px)
  have oy := odd_support h hb er (by omega : y%2=1) ((sample_eq law (k:=3) (by decide) ray by' (Nat.ModEq.refl y)).mpr py)
  omega

def Classes (S : Set ℕ) : Prop :=
  (∃ k, ∀ n ≥ k, n∈S → n%12=0 ∨ n%12=8 ∨ n%12=10) ∨
  (∃ k, ∀ n ≥ k, n∈S → n%12=1 ∨ n%12=8 ∨ n%12=10) ∨
  (∃ k, ∀ n ≥ k, n∈S → n%12=5 ∨ n%12=8)

theorem refine_classes (good : Good S) (h6 : 6∈S) (coarse : Three S) : Classes S := by
  rcases coarse with ordinary | firstClass | both | fifth
  · exact .inl ordinary
  · exact .inr (.inl firstClass)
  · obtain ⟨m,hm⟩ := both
    by_cases h1 : Recurs S 12 1
    · obtain ⟨b,_,bm,hb⟩ := h1 0
      obtain ⟨x,bx,xm,ex⟩ := h1 (bound 6 b)
      refine .inr (.inl ⟨m+bound 6 b,fun n hn nm => ?_⟩)
      rcases hm n (by omega) nm with e | e
      · exact .inl e
      exact (no_one_five good h6 bm hb xm nm bx (by omega) ex e).elim
    unfold Recurs at h1
    push Not at h1
    obtain ⟨v,hv⟩ := h1
    refine .inr (.inr ⟨m+v,fun n hn nm => ?_⟩)
    exact .inl ((hm n (by omega) nm).resolve_left (hv n (by omega) nm))
  · exact .inr (.inr fifth)

/-- All sufficiently large normalized multiples of d in a good set containing
    6d lie in one of the three lists {0,8,10}, {1,8,10}, {5,8} modulo 12. -/
theorem six_classes (good : Good S) (hd : 0<d) (h6 : d*6 ∈ S) :
    Classes {n | d*n∈S} :=
  refine_classes (pull good hd) h6 (six good hd h6)

#print axioms phase
#print axioms no_one_five
#print axioms six_classes
end BCert.RayGap
