import Row12Chain
import FullPeriod
import Rigidity

/-! A short window for the full hereditary test at 1,2,4p.
    A single successful aligned test certifies the least period. -/
namespace BCert.Row12
variable {L : Set Pos} {p n M : ℕ}

def Accept (p n : ℕ) : Prop := Good (members [n,4*p,2,1])

def Start (p : ℕ) : ℕ := 2*T (2*p)

theorem start_eq (p : ℕ) : Start p = 8*p^2+4*p+2 := by
  rw [Start,T,if_neg (by omega)]
  ring

theorem start_big (hp : 0<p) : 8 ≤ Start p := by
  have sq : 0<p^2 := Nat.pow_pos hp
  rw [start_eq]
  omega

theorem hit_four (hp : 0<p) (hn : Start p ≤ n) (ok : Accept p n) : 4 ∣ n := by
  have g : Good (members [n,4*p,2,1]) := ok
  have be := start_big hp
  exact Two.obstruction g (by simp [members]) (b:=1) (by simp [members]) (by decide)
    (by simp [members]) (by unfold Two.threshold;omega)

/-- This is periodicity for all the subset tests on every integer in the
    tail. In particular no divisibility of the proposed addition is assumed. -/
theorem accept_step (hp : 0<p) (hn : Start p ≤ n) :
    Accept p (n+8*p) ↔ Accept p n := by
  by_cases d : 4 ∣ n
  · obtain ⟨q,rfl⟩ := d
    obtain ⟨L,law⟩ := exists_game
    unfold Start at hn
    rw [show 4*q+8*p=4*(q+2*p) by ring]
    exact joint_period law hp (by omega)
  exact iff_of_false (fun a => d (by have := hit_four hp (by omega : Start p ≤ n+8*p) a;omega))
    (fun a => d (hit_four hp hn a))

theorem repeat_add (hp : 0<p) (hn : Start p ≤ n) (k : ℕ) :
    Accept p (n+8*p*k) ↔ Accept p n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,accept_step hp (by omega : Start p≤n+8*p*k),ih]

/-- A single block suffices to test for arbitrarily large individual
    additions, whether or not the multiples of 8p all fail. -/
theorem finite_block (hp : 0<p) :
    (∀ K, ∃ n>K, Accept p n) ↔
    (∃ n, Start p ≤ n ∧ n < Start p+8*p ∧ Accept p n) := by
  constructor
  · intro h
    obtain ⟨j,hj,ok⟩ := h (Start p)
    let z := (j-Start p) % (8*p)
    have hz : z < 8*p := Nat.mod_lt _ (by omega)
    have eq : Start p+z+8*p*((j-Start p)/(8*p))=j := by
      have d := Nat.mod_add_div (j-Start p) (8*p)
      unfold z
      omega
    refine ⟨Start p+z,by omega,by omega,?_⟩
    apply (repeat_add hp (by omega : Start p ≤ Start p+z) ((j-Start p)/(8*p))).mp
    rwa [eq]
  · rintro ⟨n,hn,_,ok⟩ K
    refine ⟨n+8*p*(K+1),?_,(repeat_add hp hn _).mpr ok⟩
    have := Nat.mul_le_mul_right (K+1) (show 1 ≤ 8*p by omega)
    omega

private def seed (p : ℕ) : Finset ℕ := [4*p,2,1].toFinset

private theorem as_set (p n : ℕ) :
    insert n (seed p : Set ℕ) = members [n,4*p,2,1] := by
  ext x
  simp [seed,members]

/-- If the first aligned point past the bound succeeds, every eventual
    period of the entire extension test must be divisible by 8p. -/
theorem least_period (hp : 0<p) (ok : aligned p (p+1)) :
    (∃ N, ∀ n≥N, Accept p (n+M) ↔ Accept p n) ↔ 8*p ∣ M := by
  constructor
  · rintro ⟨N,step⟩
    have pos : ∀ a∈seed p, 0<a := by
      intro a ha
      simp [seed] at ha
      omega
    have hits : ∀ K, ∃ x>K, Good (insert x (seed p : Set ℕ)) ∧ ∀ a∈seed p, 2*a ∣ x := by
      intro K
      let k := K+p+1
      have pk : p<k := by unfold k;omega
      have lt : K<8*p*k := by
        have := Nat.mul_le_mul_right k (show 1 ≤ 8*p by omega)
        unfold k at *
        omega
      refine ⟨8*p*k,lt,?_,?_⟩
      · obtain ⟨L,law⟩ := exists_game
        rw [as_set]
        exact (aligned_tail law hp pk).mpr ((aligned_tail law hp (by omega : p<p+1)).mp ok)
      intro a ha
      simp [seed] at ha
      rcases ha with rfl|rfl|rfl
      · exact ⟨k,by ring⟩
      · exact ⟨2*p*k,by ring⟩
      exact ⟨4*p*k,by ring⟩
    have per : ∃ N, ∀ y≥N, Good (insert (y+M) (seed p : Set ℕ)) ↔
        Good (insert y (seed p : Set ℕ)) := by
      refine ⟨N,fun y hy => ?_⟩
      rw [as_set,as_set]
      exact step y hy
    have d := common_factor_of_unbounded pos hits per
    rw [Finset.lcm_dvd_iff] at d
    rw [show 8*p=2*(4*p) by ring]
    exact d _ (by simp [seed])
  rintro ⟨k,rfl⟩
  exact ⟨Start p,fun _ hn => repeat_add hp hn k⟩

#print axioms accept_step
#print axioms finite_block
#print axioms least_period
end BCert.Row12
