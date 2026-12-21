import AllSeeds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

/-! A finite criterion for chains of separate additions to one fixed seed.
    The result does not assert that several such additions work jointly. -/

namespace BCert.Tower

def Through (f : ℕ → Prop) (a n : ℕ) : Prop :=
  ∃ z : ℕ → ℕ,
    (∀ i ≤ n, 0 < z i ∧ a ∣ z i ∧ f (z i)) ∧
    (∀ i < n, 2 * z i ∣ z (i+1))

def Infinite (f : ℕ → Prop) (a : ℕ) : Prop :=
  ∃ z : ℕ → ℕ,
    (∀ i, 0 < z i ∧ a ∣ z i ∧ f (z i)) ∧
    (∀ i, 2 * z i ∣ z (i+1))

def Window (f : ℕ → Prop) (a T e v : ℕ) : Prop :=
  ∃ y, T ≤ y ∧ y < T + 2^e*v ∧ a ∣ y ∧ 2^e ∣ y ∧ f y

private theorem iterated {f : ℕ → Prop} {T p : ℕ}
    (period : ∀ x ≥ T, f (x+p) ↔ f x) (x : ℕ) (hx : T ≤ x) (k : ℕ) :
    f (x+p*k) ↔ f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,period _ (by omega),ih]

private theorem height {z : ℕ → ℕ} {n : ℕ}
    (pos : ∀ i ≤ n, 0 < z i) (step : ∀ i < n, 2 * z i ∣ z (i+1)) :
    n < z n ∧ 2^n ∣ z n := by
  induction n with
  | zero => exact ⟨pos _ le_rfl,by simp⟩
  | succ n ih =>
    have H := ih (fun i hi => pos i (by omega)) (fun i hi => step i (by omega))
    have R := step n (by omega)
    have L := Nat.le_of_dvd (pos _ le_rfl) R
    refine ⟨by omega,?_⟩
    rw [Nat.pow_succ,Nat.mul_comm]
    exact dvd_trans (Nat.mul_dvd_mul_left 2 H.2) R

theorem extract {f : ℕ → Prop} {a T e v : ℕ}
    (hv : v%2=1) (ha : a ∣ 2^e*v)
    (period : ∀ x ≥ T, f (x+2^e*v) ↔ f x)
    (ok : Through f a (max (Nat.clog 2 T) e)) : Window f a T e v := by
  let n := max (Nat.clog 2 T) e
  obtain ⟨z,good,step⟩ := ok
  have H := height (n:=n) (z:=z) (fun i hi => (good i hi).1) step
  have E : 2^e ∣ z n := dvd_trans (Nat.pow_dvd_pow _ (le_max_right _ _)) H.2
  have G := good n le_rfl
  have lt : T ≤ z n :=
    le_trans (Nat.le_pow_clog (by decide : 1<2) T)
      (le_trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_left _ e))
        (Nat.le_of_dvd G.1 H.2))
  let p := 2^e*v
  have hp : 0<p := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  let y := T + (z n - T)%p
  let k := (z n - T)/p
  have eq : y+p*k=z n := by
    dsimp [y,k]
    rw [Nat.add_assoc,Nat.mod_add_div]
    omega
  have low : T ≤ y := Nat.le_add_right _ _
  refine ⟨y,low,Nat.add_lt_add_left (Nat.mod_lt _ hp) _,?_,?_,?_⟩
  · apply (Nat.dvd_add_left (Nat.dvd_mul_right_of_dvd ha k)).mp
    rw [eq]
    exact G.2.1
  · apply (Nat.dvd_add_left (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right (2^e) v) k)).mp
    rw [eq]
    exact E
  · apply (iterated period y low k).mp
    rw [eq]
    exact G.2.2

theorem geometric {f : ℕ → Prop} {a T e v : ℕ}
    (hv : v%2=1)
    (period : ∀ x ≥ T, f (x+2^e*v) ↔ f x)
    (ok : Window f a T e v) :
    ∃ y, T ≤ y ∧ y < T + 2^e*v ∧
      (∀ i : ℕ, T ≤ y*(v+1)^i ∧ a ∣ y*(v+1)^i ∧ f (y*(v+1)^i)) ∧
      (∀ i : ℕ, 2*(y*(v+1)^i) ∣ y*(v+1)^(i+1)) := by
  obtain ⟨y,hy,bound,aa,ee,fy⟩ := ok
  refine ⟨y,hy,bound,?_,?_⟩
  · intro i
    induction i with
    | zero => simp [hy,aa,fy]
    | succ i ih =>
      rw [Nat.pow_succ, ←Nat.mul_assoc]
      let x := y*(v+1)^i
      have pos : T ≤ x := ih.1
      have ee' : 2^e ∣ x := Nat.dvd_mul_right_of_dvd ee _
      obtain ⟨q,hq⟩ := ee'
      have eq : x*(v+1) = x+2^e*v*q := by
        rw [Nat.mul_add,Nat.mul_one,Nat.add_comm,Nat.mul_right_comm (2^e),←hq]
      refine ⟨?_,Nat.dvd_mul_right_of_dvd ih.2.1 _,?_⟩
      · change T ≤ x*(v+1)
        rw [eq];omega
      · change f (x*(v+1))
        rw [eq,iterated period _ pos]
        exact ih.2.2
  · intro i
    rw [Nat.pow_succ, ←Nat.mul_assoc y, Nat.mul_comm 2]
    exact Nat.mul_dvd_mul_left _ (show 2∣v+1 by omega)

theorem finite_criterion {f : ℕ → Prop} {a T e v : ℕ}
    (hT : 0<T) (hv : v%2=1) (ha : a ∣ 2^e*v)
    (period : ∀ x ≥ T, f (x+2^e*v) ↔ f x) :
    (Through f a (max (Nat.clog 2 T) e) ↔ Window f a T e v) ∧
    (Infinite f a ↔ Window f a T e v) := by
  have weak : Infinite f a → Through f a (max (Nat.clog 2 T) e) := by
    rintro ⟨z,good,step⟩
    exact ⟨z,fun i _ => good i,fun i _ => step i⟩
  have strong : Window f a T e v → Infinite f a := by
    intro ok
    obtain ⟨y,_,_,good,step⟩ := geometric hv period ok
    exact ⟨fun i => y*(v+1)^i,fun i => ⟨lt_of_lt_of_le hT (good i).1,(good i).2⟩,step⟩
  have mid := extract hv ha period
  exact ⟨⟨mid,weak ∘ strong⟩,⟨mid ∘ weak,strong⟩⟩

/-- The arbitrary lower bound B can be selected at or above every seed member.
    With a twice the maximum, every later number has the prescribed
    even quotient over the maximum. -/
def separate (s : Finset ℕ) (B x : ℕ) : Prop :=
  B < x ∧ Good (insert x (s : Set ℕ))

theorem all_seeds (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) (B a : ℕ) (ha : 0<a) :
    ∃ T e v : ℕ, 0<T ∧ v%2=1 ∧ a ∣ 2^e*v ∧
      (∀ x ≥ T, separate s B (x+2^e*v) ↔ separate s B x) ∧
      (Through (separate s B) a (max (Nat.clog 2 T) e) ↔ Window (separate s B) a T e v) ∧
      (Infinite (separate s B) a ↔ Window (separate s B) a T e v) := by
  obtain ⟨N,p,hp,period⟩ := extension_periodic_finset s hs
  obtain ⟨e,v,odd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.ne_of_gt (Nat.mul_pos hp ha)) 2 (by decide)
  let T := N+B+1
  have ht : 0<T := by dsimp [T];omega
  have hv : v%2=1 := by omega
  have div : a ∣ 2^e*v := by rw [←eq];exact Nat.dvd_mul_left _ _
  have ph : ∀ x ≥ T, separate s B (x+2^e*v) ↔ separate s B x := by
    intro x hx
    have big : B < x := by dsimp [T] at hx;omega
    have stable : N ≤ x := by dsimp [T] at hx;omega
    unfold separate
    rw [←eq,iterated (f := fun z => Good (insert z (s : Set ℕ))) (p:=p) period x stable a]
    simp [big,show B < x+p*a by omega]
  exact ⟨T,e,v,ht,hv,div,ph,finite_criterion ht hv div ph⟩

/-- For an infinite good even-quotient chain containing the seed,
    the window test cannot be empty once a = 2m for a chain member m. -/
theorem necessary {s : Finset ℕ} {B m T e v : ℕ} {S : Set ℕ}
    (good : Good S) (inc : (s : Set ℕ) ⊆ S) (hm : m ∈ S)
    (inf : S.Infinite) (chain : ∀ x ∈ S, ∀ y ∈ S, x < y → 2*x ∣ y)
    (hv : v%2=1) (ha : 2*m ∣ 2^e*v)
    (period : ∀ x ≥ T, separate s B (x+2^e*v) ↔ separate s B x) :
    Window (separate s B) (2*m) T e v := by
  have pick : ∀ x : ℕ, ∃ y ∈ S, x < y := fun x => inf.exists_gt x
  choose y inside above using pick
  let z : ℕ → ℕ := Nat.rec (y (max B m)) (fun _ x => y x)
  have base : ∀ i, z i ∈ S ∧ max B m < z i := by
    intro i
    induction i with
    | zero => exact ⟨inside _,above _⟩
    | succ i ih => exact ⟨inside _,lt_trans ih.2 (above _)⟩
  refine extract hv ha period ⟨z,?_,?_⟩
  · intro i _
    obtain ⟨zi,hi⟩ := base i
    refine ⟨by omega,chain m hm (z i) zi (by omega),by omega,?_⟩
    intro L law U ne sub
    apply good L law U ne
    intro x hx
    rcases Set.mem_insert_iff.mp (sub hx) with rfl | h
    · exact zi
    · exact inc h
  · intro i _
    exact chain _ (base i).1 _ (base (i+1)).1 (above _)

#print axioms geometric
#print axioms finite_criterion
#print axioms all_seeds
#print axioms necessary
end BCert.Tower
