import ExtractLimit
import Rigidity

/-! Factor a subsequence into an increasing divisibility part and parts
coprime to each other. The construction applies even before any game tests. -/

namespace BCert.Residues

structure Frame (S : Set ℕ) (x g h : ℕ → ℕ) : Prop where
  grows : StrictMono x
  inside : ∀ i, x i ∈ S
  gp : ∀ i, 0 < g i
  hp : ∀ i, 0 < h i
  split : ∀ i, g i * h i = x i
  fixed : ∀ i j, i < j → Nat.gcd (x i) (x j) = g i

variable {S : Set ℕ} {x g h : ℕ → ℕ} {i j : ℕ}

theorem frame (I : S.Infinite) :
    ∃ x g h, Frame S x g h := by
  obtain ⟨ξ,hit⟩ := extract I
  obtain ⟨x,grows,info,_,H⟩ := select hit (fun _ _ => True)
    (fun _ => ⟨1,0,by decide,by simp⟩)
  let g := fun i => Nat.gcd (ξ.val (x i)) (x i)
  have dvd (i : ℕ) : g i ∣ x i := Nat.gcd_dvd_right _ _
  have gp (i : ℕ) : 0 < g i := Nat.gcd_pos_of_pos_right _ (info i).1
  refine ⟨x,g,fun i => x i / g i,grows,fun i => (info i).2,gp,
    fun i => Nat.div_pos (Nat.le_of_dvd (info i).1 (dvd i)) (gp i),
    fun i => Nat.mul_div_cancel' (dvd i),?_⟩
  intro i j lt
  obtain ⟨b,F,_,R⟩ := H j
  rw [Nat.gcd_comm]
  exact (R (x i) (info i).1 (by have := F i lt; omega)).gcd_eq

namespace Frame
variable (F : Frame S x g h)
include F

theorem pos (i : ℕ) : 0 < x i := (F.split i) ▸ Nat.mul_pos (F.gp i) (F.hp i)

theorem tower (lt : i < j) : g i ∣ g j := by
  rw [← F.fixed j (j+1) (by omega)]
  refine Nat.dvd_gcd ?_ ?_
  · rw [← F.fixed i j lt]
    exact Nat.gcd_dvd_right _ _
  · rw [← F.fixed i (j+1) (by omega)]
    exact Nat.gcd_dvd_right _ _

theorem quot (lt : i < j) :
    Nat.Coprime (h i) (g j / g i * h j) := by
  change Nat.gcd (h i) (g j / g i * h j) = 1
  apply Nat.mul_left_cancel (F.gp i)
  rw [Nat.mul_one,← Nat.gcd_mul_left,← Nat.mul_assoc,Nat.mul_div_cancel' (F.tower lt),
    F.split,F.split,F.fixed i j lt]

theorem free (lt : i < j) : Nat.Coprime (h i) (h j) :=
  (F.quot lt).of_dvd_right (dvd_mul_left _ _)

theorem sub {u : ℕ → ℕ} (hu : StrictMono u) :
    Frame S (x ∘ u) (g ∘ u) (h ∘ u) :=
  ⟨F.grows.comp hu,fun _ => F.inside _,fun _ => F.gp _,fun _ => F.hp _,
   fun _ => F.split _,fun _ _ ij => F.fixed _ _ (hu ij)⟩

end Frame

#print axioms frame
#print axioms Frame.tower
#print axioms Frame.quot
#print axioms Frame.free
end BCert.Residues
