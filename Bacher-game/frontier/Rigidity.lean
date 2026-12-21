import TwoRow
import ScaleBlock
import RatioPass

namespace BCert.Two
open Multiset PairWindow
variable {L : Set BCert.Pos} {b n d : ℕ} {S : Set ℕ}

theorem pair_two (law : BCert.IsPSet L) (hn : 0<n) :
    pair 2 n ∈ L ↔ n%4=0 ∨ n%4=1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n=1
    · subst n
      have P := BacherTriple.even_ratio_pair law (by decide : 0<1)
        (by decide : 0<2) (by decide)
      rw [PairWindow.swap]
      exact iff_of_true (by simpa [BacherTriple.du,pair] using P) (by decide)
    by_cases f : n=2
    · subst n
      exact iff_of_false (PairWindow.diag law _ (by decide)) (by decide)
    have u : pair 2 n ∈ L ↔ pair 2 (n-2) ∉ L := by
      have sub := PairWindow.subtract law (n-2) 2 (by omega) (by decide)
      rwa [Nat.sub_add_cancel (by omega),PairWindow.swap n 2,PairWindow.swap (n-2) 2] at sub
    rw [u,show (pair 2 (n-2) ∉ L) ↔ ¬ ((n-2)%4=0 ∨ (n-2)%4=1) from not_congr (ih _ (by omega) (by omega))]
    omega

theorem base (law : BCert.IsPSet L) (hn : 0<n) : F L 1 n ↔ n%4=0 := by
  have E : n ::ₘ 1 ::ₘ 2 ::ₘ (0 : BCert.Pos) = BacherTriple.tri 1 2 n := by
    rw [cons_swap n 1,cons_swap n 2]
  unfold F
  rw [E,BacherTriple.triple_outcome law (by decide : 0<2) hn]
  change (2%2=1 ∧ n%2=1) ∨ (2%2=0 ∧ n%2=0 ∧ pair 2 n ∈ L) ↔ n%4=0
  rw [pair_two law hn]
  omega

/-- A uniform threshold for every odd b, with no hypothesis on other heaps. -/
theorem tail (law : BCert.IsPSet L) (odd : b%2=1) (hn : threshold b ≤ n) :
    F L b n ↔ n%4=target b := by
  induction b using Nat.strong_induction_on generalizing n with
  | h b ih =>
    by_cases e : b=1
    · subst b
      exact base law (by unfold threshold at hn;omega)
    have hb : 2<b := by omega
    have t : b < threshold (b-2) ∧ threshold (b-2)+6*b+4 ≤ threshold b := by
      obtain ⟨j,rfl⟩ : ∃ j, b=j+2 := ⟨b-2,by omega⟩
      unfold threshold
      rw [Nat.add_sub_cancel]
      ring_nf
      omega
    apply row_step law hb odd t.1 _ (by omega)
    exact fun k hk => ih (b-2) (by omega) (by omega) hk

private theorem pair_good (law : BCert.IsPSet L) (good : Good S) (h2 : 2∈S)
    (hn : n∈S) (ne : n≠2) : pair 2 n ∈ L := by
  have H := good L law {2,n} (by simp) (by
    intro w hw
    change w ∈ ({2,n} : Finset ℕ) at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl <;> assumption)
  rw [Finset.insert_val_of_notMem (by simpa using ne.symm),Finset.singleton_val] at H
  exact H

/-- A single odd witness provides a computable threshold. Only pairs
    with 2 and triples containing 2 and b are needed. -/
theorem obstruction (good : Good S) (h2 : 2∈S) (hb : b∈S) (odd : b%2=1)
    (hn : n∈S) (big : threshold b ≤ n) : 4 ∣ n := by
  obtain ⟨K,law⟩ := BCert.exists_game
  have p : b%4=1 := by
    have q := (pair_two law (by omega : 0<b)).mp (pair_good law good h2 hb (by omega))
    omega
  have bn : b<n ∧ 2<n := by unfold threshold at big;ring_nf at big;omega
  have tri := good K law {n,b,2} (by simp) (by
    intro z hz
    change z ∈ ({n,b,2} : Finset ℕ) at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption)
  rw [Finset.insert_val_of_notMem (by simp;omega),Finset.insert_val_of_notMem (by simp;omega),
    Finset.singleton_val] at tri
  have q := (tail law odd big).mp tri
  exact Nat.dvd_of_mod_eq_zero (by simpa [target,p] using q)

/-- At every scale, a good set containing 2d can have only finitely many
    multiples of d outside the multiples of 4d. -/
theorem rigidity (good : Good S) (hd : 0<d) (h2 : d*2 ∈ S) :
    ∃ m, ∀ n ≥ m, d*n ∈ S → 4 ∣ n := by
  let T : Set ℕ := {x | d*x ∈ S}
  have g : Good T := pull good hd
  by_cases ex : ∃ b ∈ T, b%2=1
  · obtain ⟨b,hb,ob⟩ := ex
    exact ⟨threshold b,fun _ le h => obstruction g h2 hb ob h le⟩
  · obtain ⟨K,law⟩ := BCert.exists_game
    refine ⟨3,?_⟩
    intro n big hn
    have even : n%2 ≠ 1 := fun h => ex ⟨n,hn,h⟩
    have p := (pair_two law (by omega : 0<n)).mp (pair_good law g h2 hn (by omega))
    omega

/-- Every anchor a yields a two-sided divisibility rule in the tail:
    once a divides twice a member, twice a must divide that member. -/
theorem anchor (good : Good S) {a : ℕ} (pa : 0<a) (ha : a∈S) :
    ∃ m, ∀ x ≥ m, x∈S → (a ∣ 2*x ↔ 2*a ∣ x) := by
  have rev (x : ℕ) (h : 2*a ∣ x) : a ∣ 2*x :=
    dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ _) h) _
  by_cases ev : 2∣a
  · obtain ⟨d,he⟩ := ev
    rw [Nat.mul_comm] at he
    subst a
    obtain ⟨k,hk⟩ := rigidity good (show 0<d by omega) ha
    refine ⟨d*k,fun x hx xm => ⟨?_,rev x⟩⟩
    intro h
    rw [Nat.mul_comm d] at h
    obtain ⟨n,rfl⟩ := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp h
    obtain ⟨j,rfl⟩ := hk n (Nat.le_of_mul_le_mul_left hx (by omega)) xm
    exact ⟨j,by ring⟩
  have ag : Good {x | a*x ∈ S} := pull good pa
  obtain ⟨K,law⟩ := BCert.exists_game
  refine ⟨a+1,fun x hx xm => ⟨?_,rev x⟩⟩
  intro h
  have cp := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (show a%2=1 by omega))
  obtain ⟨n,rfl⟩ := cp.dvd_of_dvd_mul_left h
  have ne : n ≠ 1 := by intro e; rw [e,mul_one] at hx; omega
  have pn : 0<n := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hx; omega)
  have m1 : 1 ∈ {x | a*x ∈ S} := by change a*1∈S;simpa using ha
  have p := ag K law {n,1} (by simp) (by
    intro w hw
    change w ∈ ({n,1} : Finset ℕ) at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact xm
    · exact m1)
  rw [Finset.insert_val_of_notMem (by simpa using ne), Finset.singleton_val] at p
  have bad : n%2=0 := (PairWindow.scaled_pair law (by decide : 0<1) pn).mp (by
    rw [mul_one,PairWindow.swap]
    exact p)
  obtain ⟨i,rfl⟩ := Nat.dvd_of_mod_eq_zero bad
  exact ⟨i,by ring⟩

#print axioms anchor
#print axioms pair_two
#print axioms tail
#print axioms obstruction
#print axioms rigidity
end BCert.Two
