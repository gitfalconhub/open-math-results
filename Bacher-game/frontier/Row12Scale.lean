import Row12SeventyTwo

namespace BCert.Row12
variable {S : Set ℕ} {d p n : ℕ}

/-- Pulling back four named heaps from an arbitrary good set gives
    the same all-subset test as in the normalized family. -/
theorem from_set (good : Good S) (hd : 0<d) (one : d∈S) (two : 2*d∈S)
    (anchor : 4*p*d∈S) (hit : d*n∈S) : Accept p n := by
  have g := pull good hd
  intro L law U ne inc
  apply g L law U ne
  intro u hu
  change d*u∈S
  have chosen : u∈members [n,4*p,2,1] := inc hu
  simp [members] at chosen
  rcases chosen with rfl|rfl|rfl|rfl
  · exact hit
  · rwa [Nat.mul_comm]
  · rwa [Nat.mul_comm]
  simpa using one

/-- For every scale, filter the multiples of d in any good set that
    contains d, 2d and 72d. -/
theorem filter72 (good : Good S) (hd : 0<d) (one : d∈S) (two : 2*d∈S)
    (anchor : 72*d∈S) (hit : d*n∈S) (hn : 72<n) : at72 n = true :=
  (exact72 hn).mp (from_set (p:=18) good hd one two anchor hit)

/-- No larger multiple at any scale. The other elements of S need
    not be comparable by divisibility. -/
theorem block72 (good : Good S) (hd : 0<d) (one : d∈S) (two : 2*d∈S)
    (anchor : 72*d∈S) {x : ℕ} (hit : x∈S) (big : 72*d<x) : ¬72*d ∣ x := by
  rintro ⟨k,rfl⟩
  have eq : 72*d*k=d*(72*k) := by ring
  rw [eq] at big hit
  rw [Nat.mul_comm 72 d] at big
  have gt := Nat.lt_of_mul_lt_mul_left big
  exact no_multiple72 gt (dvd_mul_right _ _) (from_set (p:=18) good hd one two anchor hit)

/-- A single query suffices to forbid all late multiples at arbitrary
    scales, including multiples with odd quotient. -/
theorem bound_after_failure (good : Good S) (hd : 0<d) (hp : 0<p)
    (one : d∈S) (two : 2*d∈S) (anchor : 4*p*d∈S)
    (fail : ¬aligned p (p+1)) {k : ℕ} (hit : (4*p*d)*k∈S)
    (late : 2*p < k) : False := by
  obtain ⟨L,law⟩ := exists_game
  have pa : 0 < 4*p*d := Nat.mul_pos (by omega) hd
  have gt : 4*p*d < (4*p*d)*k := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1<k by omega) pa
  let a := 4*p*d
  have pair := good L law {a,a*k} (by simp) (by
    intro y hy
    change y∈({a,a*k} : Finset ℕ) at hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact anchor
    exact hit)
  have ne : a ≠ a*k := gt.ne
  rw [Finset.insert_val_of_notMem (by simp [ne]),Finset.singleton_val,Nat.mul_comm a k] at pair
  have even := (PairWindow.scaled_pair law pa (by omega : 0<k)).mp pair
  obtain ⟨t,rfl⟩ := Nat.dvd_of_mod_eq_zero even
  rw [show 4*p*d*(2*t)=d*(8*p*t) by ring] at hit
  have aok : aligned p t := from_set good hd one two anchor hit
  exact fail ((aligned_tail law hp (by omega : p<p+1)).mpr
    ((aligned_tail law hp (by omega : p<t)).mp aok))

#print axioms filter72
#print axioms block72
#print axioms bound_after_failure
end BCert.Row12
