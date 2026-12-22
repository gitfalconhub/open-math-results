import CopyTest
import Row12Sieve
import SeventyScale
import TripleClass

namespace BCert.Copies
open Residues _root_.BCert.Single
variable {A S : Set ℕ} {s : List ℕ} {b k r : ℕ}

/-- If finite individual choices are known, the stronger hypothesis
    about the whole superset follows. The number 0 can be ignored. -/
theorem few (width : ∀ t ∈ s, t ≤ b) (no : ¬Unbounded s) :
    Bounded (members s) := by
  intro T g inc
  obtain ⟨m,H⟩ := not_forall.mp no
  apply (Set.finite_Iic (b+m)).subset
  intro y hy
  change y ≤ b+m
  by_contra! high
  refine H ⟨y,by omega,by omega,fun h => high.not_ge ((width _ h).trans (by omega)),?_⟩
  intro L law U ne sub
  refine g L law U ne ?_
  intro z hz
  rcases List.mem_cons.mp (sub hz) with rfl|mem
  · exact hy
  exact inc mem

theorem stops72 : Stops (members [72,2,1]) := by
  intro T g inc
  apply (Set.finite_Iic (1 : ℕ)).subset
  intro d hd
  have data := Row12.nine (d:=1) (n:=d*72) g (by decide)
    (inc (by simp [members])) (inc (by simp [members])) (inc (by simp [members]))
    (by rw [one_mul];exact hd.2 72 (by simp [members]))
    (by have := hd.1; omega) (by omega)
  change d ≤ 1
  omega

theorem stops16 : Stops (members [16,12,3]) := by
  apply stops (k:=3) _ (by decide) (by simp [members])
  exact few (b:=16) (by simp) (exact_bounded Sixteen.three.2)

theorem stops24 : Stops (members [24,4,3]) := by
  apply stops (k:=4) _ (by decide) (by simp [members])
  intro T g inc
  exact Seventy.finite g (inc (by simp [members])) (inc (by simp [members])) (inc (by simp [members]))

def Required (A : Set ℕ) (p : ℕ) : Prop :=
  ∀ B : ℕ, ∃ d > B, Rough B d ∧ CompatibleScales A p d

theorem requires_two (endRule : Stops A) (pk : 0 < k) (pr : 0 < r)
    (even : r%2=0) (small : r ∣ 12) (skip : ¬3 ∣ r)
    (a : k ∈ A) (b : k*r ∈ A)
    (good : Good S) (inf : (Occurs A S).Infinite) : Required A 2 := by
  obtain ⟨p,(rfl|⟨_,dv⟩),H⟩ := rough_scales endRule good inf pk pr even small a b
  · exact H
  exact (skip dv).elim

theorem at72 (good : Good S) (inf : (Occurs (members [72,2,1]) S).Infinite) :
    Required (members [72,2,1]) 2 :=
  requires_two (k:=1) (r:=2) stops72 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by simp [members]) (by simp [members]) good inf

theorem at16 (good : Good S) (inf : (Occurs (members [16,12,3]) S).Infinite) :
    Required (members [16,12,3]) 2 :=
  requires_two (k:=3) (r:=4) stops16 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by simp [members]) (by simp [members]) good inf

theorem at24 (good : Good S) (inf : (Occurs (members [24,4,3]) S).Infinite) :
    Required (members [24,4,3]) 2 ∨ Required (members [24,4,3]) 3 := by
  obtain ⟨p,(rfl|⟨rfl,_⟩),H⟩ := rough_scales (k:=4) (r:=6) stops24 good inf
    (by decide) (by decide) (by decide) (by decide) (by simp [members]) (by simp [members])
  · exact Or.inl H
  exact Or.inr H

#print axioms few
#print axioms stops72
#print axioms stops16
#print axioms stops24
#print axioms requires_two
#print axioms at72
#print axioms at16
#print axioms at24
end BCert.Copies
