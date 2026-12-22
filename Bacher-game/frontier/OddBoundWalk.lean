import OddAdvance

/-!
# Quantitative coverage by two even steps

The two-stage argument follows yuka30240, Left to Solve note 2764544 on
Roland Bacher's MathOverflow question 401753, as implemented in OddSteps
and OddAdvance. Both alignments below have bounded indices.
-/

namespace BCert.OddRow.Bounded

variable {x y u v p r J : ℕ}

private theorem half_shift (eu : u%2=0) (ev : v%2=0) (i : ℕ) :
    v*(i%(u/2)) ≡ v*i [MOD u] := by
  have factor : v*(u/2) = u*(v/2) := by
    calc
      v*(u/2) = (2*(v/2))*(u/2) := congrArg (fun z => z*(u/2)) (by omega)
      _ = (2*(u/2))*(v/2) := by ring
      _ = u*(v/2) := congrArg (fun z => z*(v/2)) (by omega)
  have e : v*i = v*(i%(u/2)) + u*((v/2)*(i/(u/2))) := by
    calc
      v*i = v*(i%(u/2)+(u/2)*(i/(u/2))) := by rw [Nat.mod_add_div]
      _ = _ := by rw [Nat.mul_add,←Nat.mul_assoc v, factor, Nat.mul_assoc]
  exact (Nat.modEq_iff_exists_eq_add (by omega : v*(i%(u/2)) ≤ v*i)).mpr ⟨_,e⟩

/-- Two even steps permit halving the ordinary modulus bound. -/
theorem align_half (pu : 0<u) (pv : 0<v) (eu : u%2=0) (ev : v%2=0)
    (same : x ≡ y [MOD v.gcd u]) :
    ∃ i < u/2, x+v*i ≡ y [MOD u] := by
  obtain ⟨i,j,h⟩ := align pv pu same
  refine ⟨i%(u/2),Nat.mod_lt _ (by omega),?_⟩
  have m : x+v*(i%(u/2)) ≡ x+v*i [MOD u] := (half_shift eu ev i).add_left _
  rw [h] at m
  exact m.trans (show y+u*j ≡ y [MOD u] by unfold Nat.ModEq; rw [Nat.add_mul_mod_self_left])

/-- The largest witness needed to cover all odd residue classes modulo u. -/
def finish (r u v p : ℕ) := r + (v + u*(p-1))*(u/2-1)

theorem cover {W : ℕ → Prop} (pu : 0<u) (pv : 0<v) (eu : u%2=0)
    (ev : v%2=0) (g : v.gcd u ∣ 2)
    (step : ∀ x>J, x%2=1 → W x → W (x+u))
    (extra : ∀ x>J, x%2=1 → W x → ∃ k < p, W (x+v+u*k))
    (hr : J<r) (odd : r%2=1) (hit : W r) :
    ∀ n ≥ finish r u v p, n%2=1 → W n := by
  have many (i : ℕ) : ∃ j ≤ i*(p-1), W (r+v*i+u*j) := by
    induction i with
    | zero => exact ⟨0,by simp,by simpa using hit⟩
    | succ i ih =>
      obtain ⟨j,bound,hj⟩ := ih
      have q : (r+v*i+u*j)%2=1 := by rw [parity_add eu,parity_add ev,odd]
      obtain ⟨k,lt,hk⟩ := extra _ (by omega) q hj
      refine ⟨j+k,by rw [Nat.succ_mul]; omega,?_⟩
      rw [Nat.mul_succ,Nat.mul_add]
      rwa [show r+(v*i+v)+(u*j+u*k)=r+v*i+u*j+v+u*k by omega]
  intro n hn on'
  have same : r ≡ n [MOD 2] := odd.trans on'.symm
  obtain ⟨i,hi,e⟩ := align_half pu pv eu ev (same.of_dvd g)
  obtain ⟨j,hj,w⟩ := many i
  have le : r+v*i+u*j ≤ n := by
    calc
      r+v*i+u*j ≤ r+v*i+u*(i*(p-1)) := Nat.add_le_add_left (Nat.mul_le_mul_left u hj) _
      _ = r+(v+u*(p-1))*i := by ring
      _ ≤ finish r u v p := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ ≤ n := hn
  have congr : r+v*i+u*j ≡ n [MOD u] := by
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
    exact e
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add le).mp congr
  rw [hk]
  exact walk eu (by omega) (by rw [parity_add eu,parity_add ev,odd]) w step k

#print axioms align_half
#print axioms cover
end BCert.OddRow.Bounded
