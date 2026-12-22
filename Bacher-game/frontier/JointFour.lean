import JointCores
import RayExclusions
import FourSeed

namespace BCert.Residues
open Multiset PairWindow
variable {ξ : Residues} {b n : ℕ}

private theorem singleton_loss {L : Set BCert.Pos} (law : BCert.IsPSet L) (a : ℕ) :
    a ::ₘ (0 : BCert.Pos) ∈ L := by
  rw [law]
  rintro _ ⟨x,y,h,_,_,_⟩
  have := Multiset.card_le_card h
  simp at this

private theorem good_four (hb : 4 < b) (ok : b%8=1 ∨ b%8=3) :
    Good (insert b ({4} : Set ℕ)) := by
  intro L law U hn hu
  have all (x : ℕ) (hx : x∈U) : x=b ∨ x=4 := hu hx
  by_cases xb : b∈U
  · by_cases f : 4∈U
    · have eq : U={4,b} := by
        ext z
        simp only [Finset.mem_insert,Finset.mem_singleton]
        exact ⟨fun h => (all _ h).symm,by rintro (rfl|rfl) <;> assumption⟩
      rw [eq,Finset.insert_val_of_notMem (by simp;omega),Finset.singleton_val]
      exact (FourTail.pair_four law (by omega : 0<b)).mpr (by omega)
    have eq : U={b} := by
      ext z
      rw [Finset.mem_singleton]
      exact ⟨fun h => (all _ h).resolve_right (by intro e;exact f (e ▸ h)),fun e => e.symm ▸ xb⟩
    rw [eq,Finset.singleton_val]
    exact singleton_loss law b
  have only (z : ℕ) (h : z∈U) : z=4 :=
    (all _ h).resolve_left (by intro e;exact xb (e ▸ h))
  obtain ⟨z,hz⟩ := hn
  have f : 4∈U := (only z hz) ▸ hz
  have eq : U={4} := by
    ext w
    rw [Finset.mem_singleton]
    exact ⟨only _,fun e => e.symm ▸ f⟩
  rw [eq,Finset.singleton_val]
  exact singleton_loss law 4

private theorem visit_two (ξ : Residues) (m q N : ℕ) (pm : 0 < m) (pq : 0<q) :
    ∃ n>N, n ≡ ξ.val m [MOD m] ∧ n ≡ ξ.val q [MOD q] := by
  have p := Nat.mul_pos pm pq
  let n := ξ.val (m*q) + (m*q)*(N+1)
  have e : n ≡ ξ.val (m*q) [MOD m*q] := by
    unfold n Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  have := Nat.le_mul_of_pos_left (N+1) p
  exact ⟨n,by unfold n;omega,restrict e pm p (dvd_mul_right _ _),
    restrict e pq p (dvd_mul_left _ _)⟩

/-- The stable row at the old heap's own residue. A single ordinary game
    position suffices, at the explicit bound from the even-anchor theorem. -/
def ReturnFour (b : ℕ) : Prop :=
  ∀ L : Set BCert.Pos, BCert.IsPSet L →
    RayGap.triple L 4 b (b+8*RayGap.bound 4 b)

theorem return_test {L : Set BCert.Pos} (law : BCert.IsPSet L)
    (ok : b%8=1 ∨ b%8=3) (bn : RayGap.bound 4 b≤n) (en : n%8=b%8) :
    RayGap.triple L 4 b n ↔ RayGap.triple L 4 b (b+8*RayGap.bound 4 b) := by
  have p (t : ℕ) (ht : RayGap.bound 4 b≤t) :
      RayGap.triple L 4 b (t+8) ↔ RayGap.triple L 4 b t :=
    EvenRay.period_sharp law (by decide) (by decide) (by omega) (by omega) ht
  exact RayGap.same p bn (by omega) (by omega)

theorem vertex_four_iff (hb : 4 < b) (ok : b%8=1 ∨ b%8=3)
    (eq : b%8=ξ.val 8) :
    Vertex ξ {4} b ↔ PairHit ξ b ∧ ReturnFour b := by
  have pos : 0<b := by omega
  constructor
  · intro v
    constructor
    · intro L law
      obtain ⟨n,hn,cn,q⟩ := v.2.2 L law ∅ (by simp) (2*b) (by omega) 0
      apply (pair_test law pos hn cn).mp
      rw [PairWindow.swap]
      exact q
    intro L law
    obtain ⟨n,hn,cn,q⟩ := v.2.2 L law {4} (by simp) 8 (by decide) (RayGap.bound 4 b)
    have e : n%8=b%8 := by
      unfold Nat.ModEq at cn
      rw [←eq,Nat.mod_mod] at cn
      exact cn
    exact (return_test law ok hn.le e).mp q
  rintro ⟨pairHit,ret⟩
  refine ⟨by simpa using hb,by simpa only [Finset.coe_singleton] using good_four hb ok,fun L law c hc m pm B => ?_⟩
  by_cases emp : c=∅
  · subst c
    obtain ⟨n,hn,cm,cn⟩ := visit_two ξ m (2*b) B pm (by omega)
    have p := (pair_test law pos (by omega : 0<n) cn).mpr (pairHit L law)
    rw [PairWindow.swap] at p
    exact ⟨n,hn,cm,p⟩
  obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr emp
  have sub := Finset.mem_powerset.mp hc
  have e : z=4 := Finset.mem_singleton.mp (sub hz)
  have h : c={4} := Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr (e ▸ hz))
  subst c
  obtain ⟨n,hn,cm,cn⟩ := visit_two ξ m 8 (B+RayGap.bound 4 b) pm (by decide)
  unfold Nat.ModEq at cn
  rw [←eq,Nat.mod_mod] at cn
  exact ⟨n,by omega,cm,(return_test law ok (by omega) cn).mpr (ret L law)⟩

private theorem near_four (ξ : Residues) (P : ℕ → Prop) (h : Near ξ P)
    (m pm B : ℕ) (hm : 0 < m) :
    ∃ b, B+pm<b ∧ b ≡ ξ.val m [MOD m] ∧ b%8=ξ.val 8 ∧ P b := by
  have p := Nat.mul_pos hm (by decide : 0<8)
  obtain ⟨b,lt,e,g⟩ := h (m*8) p (B+pm)
  have u := restrict e (by decide : 0<8) p (dvd_mul_left _ _)
  unfold Nat.ModEq at u
  rw [Nat.mod_eq_of_lt (ξ.small 8 (by decide))] at u
  exact ⟨b,lt,restrict e hm p (dvd_mul_right _ _),u,g⟩

/-- For an admissible odd phase, infinite simultaneous pair extensions at
    anchor 4 are exactly repeated hits of the self-return and pair tests. -/
theorem joint_four_iff (ξ : Residues) (odd : ξ.val 8=1 ∨ ξ.val 8=3) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 4 < f i) ∧ Tends ξ f ∧
      ∀ i j : ℕ, i < j → Joint {4} (f i) (f j)) ↔
    Near ξ (fun b => b%8=ξ.val 8 ∧ PairHit ξ b ∧ ReturnFour b) := by
  have pos : ∀ a ∈ ({4} : Finset ℕ), 0<a := by simp
  have eq := (joint_limit_iff ξ {4} pos).symm.trans (joint_core_iff ξ {4} pos)
  simp only [Finset.sup_singleton,id_eq] at eq
  rw [eq]
  constructor
  · intro h m hm B
    obtain ⟨b,lt,e,eb,v⟩ := near_four ξ _ h m 4 B hm
    exact ⟨b,by omega,e,eb,(vertex_four_iff (by omega) (by omega) eb).mp v⟩
  intro h m hm B
  obtain ⟨b,lt,e,eb,_,v⟩ := near_four ξ _ h m 4 B hm
  exact ⟨b,by omega,e,(vertex_four_iff (by omega) (by omega) eb).mpr v⟩

#print axioms return_test
#print axioms vertex_four_iff
#print axioms joint_four_iff
end BCert.Residues
