import GcdPatterns
import RatioBound

/- Positive scales at which a fixed collection of anchors occurs.
   The template A can be any set. The growth restriction here uses
   just two of its members and ordinary P-pair compatibility. -/
namespace BCert.Copies
open Residues
variable {S A : Set ℕ} {x g h : ℕ → ℕ} {k r : ℕ}

def Occurs (A S : Set ℕ) := {d : ℕ | 0 < d ∧ ∀ a ∈ A, d*a ∈ S}

def Bounded (A : Set ℕ) := ∀ T : Set ℕ, Good T → A ⊆ T → T.Finite

/-- Only the number of copies is restricted, not the size of T. -/
def Stops (A : Set ℕ) := ∀ T : Set ℕ, Good T → A ⊆ T → (Occurs A T).Finite

theorem stops (trapped : Bounded A) (pk : 0 < k) (a : k ∈ A) : Stops A := by
  intro T g sub
  obtain ⟨m,H⟩ := (trapped T g sub).bddAbove
  apply (Set.finite_Iic m).subset
  intro z hz
  have v : z*k ≤ m := H (hz.2 k a)
  have l : z ≤ z*k := by simpa using Nat.mul_le_mul_left z pk
  exact l.trans v

theorem scales_good (good : Good S) (hk : 0 < k) (a : k ∈ A) :
    Good (Occurs A S) := by
  intro L law U ne sub
  apply pull good hk L law U ne
  intro z h
  change k*z ∈ S
  rw [Nat.mul_comm]
  exact (sub h).2 k a

private theorem game_pairs {L : Set Pos} (law : IsPSet L) (good : Good S) :
    PairWindow.PairwiseP S L := by
  intro u pu v pv ne
  have m : (↑({u,v} : Finset ℕ) : Set ℕ) ⊆ S := by
    intro z hz
    simp at hz
    rcases hz with rfl | rfl <;> assumption
  have g := good L law {u,v} (by simp) m
  rw [Finset.insert_val_of_notMem (by simp [ne]),Finset.singleton_val] at g
  exact g

private theorem unit_of_rough {v n : ℕ} (p : 0 < n) (rough : Rough n v) :
    v.Coprime n := by
  have le := Nat.le_of_dvd p (Nat.gcd_dvd_right v n)
  have gp := Nat.gcd_pos_of_pos_right v p
  change v.gcd n = 1
  by_contra e
  exact rough (v.gcd n) (by omega) le (Nat.gcd_dvd_left _ _)

/-- For each earlier common factor, later growth must eventually have
    a prime divisor in common with 2r. No boundedness assumption here. -/
theorem factor (good : Good S) (pk : 0 < k) (pr : 0 < r)
    (even : r%2=0) (small : r ∣ 12) (a : k ∈ A) (b : k*r ∈ A)
    (F : Frame (Occurs A S) x g h) (i : ℕ) :
    ∃ N, ∀ j ≥ N, i < j ∧ ¬ (g j / g i).Coprime (2*r) := by
  obtain ⟨L,law⟩ := exists_game
  have pg := F.gp i
  have fin := PairWindow.ratio_finite law (game_pairs law good) (Nat.mul_pos pk pg) pr even small
  obtain ⟨B,bound⟩ := fin.bddAbove
  obtain ⟨m,clean⟩ := F.clean (2*r)
  refine ⟨i + 1 + m + g i * B,?_⟩
  intro j hj
  have lt : i < j := by omega
  refine ⟨lt,?_⟩
  intro u
  let v := (g j / g i) * h j
  have eq : g i * v = x j := by
    unfold v
    rw [← Nat.mul_assoc,Nat.mul_div_cancel' (F.tower lt),F.split]
  have hcop := unit_of_rough (by omega : 0 < 2*r) (clean j (by omega))
  have start : PairWindow.RatioStart S (k*g i) r v := by
    refine ⟨u.mul_left hcop,?_,?_⟩
    · rw [Nat.mul_assoc,eq,Nat.mul_comm]
      exact (F.inside j).2 _ a
    rw [show k*g i*(r*v)=g i*v*(k*r) by ring,eq]
    exact (F.inside j).2 _ b
  have H : v ≤ B := bound start
  have le := Nat.mul_le_mul_left (g i) H
  rw [eq] at le
  have l : j ≤ x j := F.grows.id_le j
  exact (show g i * B < j by omega).not_ge (l.trans le)

#print axioms stops
#print axioms scales_good
#print axioms factor
end BCert.Copies
