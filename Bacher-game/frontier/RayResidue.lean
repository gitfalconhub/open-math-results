import Rigidity

namespace BCert.RayGap
open Multiset PairWindow
variable {L : Set BCert.Pos} {S : Set ℕ} {a b x y n d : ℕ}

def triple (L : Set BCert.Pos) (a b n : ℕ) : Prop :=
  n ::ₘ b ::ₘ a ::ₘ 0 ∈ L

theorem member (law : BCert.IsPSet L) (good : Good S) (ha : a∈S)
    (hb : b∈S) (hn : n∈S) (ab : a≠b) (big : a+b<n) :
    triple L a b n := by
  have tri := good L law {n,b,a} (by simp) (by
    intro z hz
    change z ∈ ({n,b,a} : Finset ℕ) at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption)
  rw [Finset.insert_val_of_notMem (by simp;omega),Finset.insert_val_of_notMem (by simp;omega),
    Finset.singleton_val] at tri
  exact tri

theorem conflict (law : BCert.IsPSet L) (ha : 0<a) (hb : 0<b) (hn : 0<n)
    (child : triple L a b n) (parent : triple L a b (n+b)) : False := by
  have pp : ∀ u ∈ [n+b,b,a], 0<u := by simp;omega
  have H := law (↑[n+b,b,a])
  simp only [move_iff _ pp] at H
  apply H.mp parent _ ⟨[n,b,a],?_,rfl⟩ child
  simp [children,picks,play,Nat.ne_of_gt hn]

theorem same {P : ℕ → Prop} {q t : ℕ} (period : ∀ k≥t, P (k+q) ↔ P k)
    (hx : t≤x) (hy : t≤y) (eq : x%q=y%q) : P x ↔ P y := by
  have run (k : ℕ) (hk : t≤k) (j : ℕ) : P (k+q*j) ↔ P k := by
    induction j with
    | zero => simp
    | succ j h =>
      rw [Nat.mul_succ,←Nat.add_assoc,period _ (by omega),h]
  have e : x+q*(y/q)=y+q*(x/q) := by
    have := Nat.mod_add_div x q
    have := Nat.mod_add_div y q
    omega
  exact (run x hx (y/q)).symm.trans (by rw [e];exact run y hy (x/q))

def bound (a b : ℕ) := b*(3*a+b)

/-- From any proved period for a triple row, obtain a forbidden modular gap. -/
theorem by_period {q : ℕ} (law : BCert.IsPSet L) (good : Good S)
    (pa : 0<a) (pb : 0<b) (ha : a∈S) (hb : b∈S) (ab : a≠b)
    (period : ∀ k≥bound a b, triple L a b (k+q) ↔ triple L a b k)
    (hx : x∈S) (hy : y∈S) (bx : bound a b≤x) (by' : bound a b≤y) :
    (x+b)%q≠y%q := by
  have big : a+b < bound a b := by
    unfold bound
    have := Nat.le_mul_of_pos_left (3*a+b) pb
    omega
  intro eq
  have u := member law good ha hb hx ab (by omega)
  have v := member law good ha hb hy ab (by omega)
  exact conflict law pa pb (by omega) u ((same period (by omega) (by omega) eq).mpr v)

def Allowed (n : ℕ) : Prop := n%12=0 ∨ n%12=1 ∨ n%12=3 ∨ n%12=5 ∨ n%12=8 ∨ n%12=10

theorem pair_six (law : BCert.IsPSet L) (hn : 0<n) : pair 6 n ∈ L ↔ Allowed n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases a : n=1
    · subst n
      have P := BacherTriple.even_ratio_pair law (by decide : 0<1)
        (by decide : 0<6) (by decide)
      rw [PairWindow.swap]
      exact iff_of_true (by simpa [BacherTriple.du,pair] using P) (by unfold Allowed;decide)
    by_cases b : n=2
    · subst n
      rw [PairWindow.swap,Two.pair_two law (by decide)]
      unfold Allowed
      decide
    by_cases c : n=3
    · subst n
      have P := BacherTriple.even_ratio_pair law (by decide : 0<3)
        (by decide : 0<2) (by decide)
      rw [PairWindow.swap]
      exact iff_of_true (by simpa [BacherTriple.du,pair] using P) (by unfold Allowed;decide)
    by_cases d : n=4
    · subst n
      rw [show 6=2+4 by decide, PairWindow.subtract law 2 4 (by decide) (by decide)]
      exact iff_of_false (fun h => h ((Two.pair_two law (by decide)).mpr (by decide)))
        (by unfold Allowed;decide)
    by_cases e : n=5
    · subst n
      rw [show 6=1+5 by decide, PairWindow.subtract law 1 5 (by decide) (by decide)]
      have no : pair 1 5 ∉ L := by
        intro p
        have v : 5%2=0 := (PairWindow.scaled_pair law (by decide : 0<1)
          (by decide : 0<5)).mp (by simpa using p)
        contradiction
      exact iff_of_true no (by unfold Allowed;decide)
    by_cases f : n=6
    · subst n
      exact iff_of_false (PairWindow.diag law _ (by decide)) (by unfold Allowed;decide)
    have u : pair 6 n ∈ L ↔ pair 6 (n-6) ∉ L := by
      have sub := PairWindow.subtract law (n-6) 6 (by omega) (by decide)
      rwa [Nat.sub_add_cancel (by omega),PairWindow.swap n 6,PairWindow.swap (n-6) 6] at sub
    rw [u,show (pair 6 (n-6) ∉ L) ↔ ¬ Allowed (n-6) from not_congr (ih _ (by omega) (by omega))]
    unfold Allowed
    omega

/-- Pair restrictions plus the existing twofold-anchor theorem discard 3 mod 12. -/
theorem initial (good : Good S) (h6 : 6∈S) :
    ∃ m, ∀ n ≥ m, n∈S → n%12=0 ∨ n%12=1 ∨ n%12=5 ∨ n%12=8 ∨ n%12=10 := by
  obtain ⟨L,law⟩ := BCert.exists_game
  obtain ⟨k,hk⟩ := Two.anchor good (by decide : 0<6) h6
  refine ⟨k+7,fun n hn nm => ?_⟩
  have H := good L law {6,n} (by simp) (by
    intro w hw
    change w ∈ ({6,n} : Finset ℕ) at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl <;> assumption)
  rw [Finset.insert_val_of_notMem (by simp;omega),Finset.singleton_val] at H
  have p := (pair_six law (by omega : 0<n)).mp H
  unfold Allowed at p
  have e := hk n (by omega) nm
  omega

end BCert.RayGap
