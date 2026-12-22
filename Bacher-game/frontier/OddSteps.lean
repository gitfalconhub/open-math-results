import OddAdjacent
import Mathlib.Data.Nat.ModEq

/- Progression bookkeeping for the propagation criterion of yuka30240,
   Left to Solve 2764544 on the board for MathOverflow 401753. -/
namespace BCert.OddRow

theorem align {x y u v : ℕ} (pu : 0<u) (pv : 0<v)
    (ok : x ≡ y [MOD u.gcd v]) : ∃ i j, x+u*i=y+v*j := by
  obtain ⟨z,hx,hy⟩ := Nat.chineseRemainder' ok
  let m := u*v*(x+y)
  have large : x+y ≤ m := Nat.le_mul_of_pos_left _ (Nat.mul_pos pu pv)
  have step (w : ℕ) (hw : w ∣ m) : z ≡ z+m [MOD w] :=
    (Nat.modEq_iff_dvd' (by omega : z≤z+m)).mpr (by simpa using hw)
  have e := hx.symm.trans (step u (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  have f := hy.symm.trans (step v (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_exists_eq_add (by omega : x≤z+m)).mp e
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega : y≤z+m)).mp f
  exact ⟨i,j,hi.symm.trans hj⟩

theorem small_gcd {a b : ℕ} (lt : a<b) (cop : a.Coprime b) :
    (a+b).gcd (2*(b-a)) ∣ 4 ∧ (2*b).gcd (a+b) ∣ 2 := by
  constructor
  · let g := (a+b).gcd (2*(b-a))
    have u : g ∣ 2*(a+b) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
    have v : g ∣ 2*(b-a) := Nat.gcd_dvd_right _ _
    have x : g ∣ 4*a := by
      rw [show 4*a=2*(a+b)-2*(b-a) by omega]
      exact Nat.dvd_sub u v
    have y : g ∣ 4*b := by
      rw [show 4*b=2*(a+b)+2*(b-a) by omega]
      exact Nat.dvd_add u v
    have e := Nat.dvd_gcd x y
    rwa [Nat.gcd_mul_left,cop.gcd_eq_one,Nat.mul_one] at e
  · let g := (2*b).gcd (a+b)
    have u : g ∣ 2*(a+b) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    have v : g ∣ 2*b := Nat.gcd_dvd_left _ _
    have x : g ∣ 2*a := by
      rw [show 2*a=2*(a+b)-2*b by omega]
      exact Nat.dvd_sub u v
    have e := Nat.dvd_gcd x v
    rwa [Nat.gcd_mul_left,cop.gcd_eq_one,Nat.mul_one] at e

theorem parity_add {r u : ℕ} (eu : u%2=0) (k : ℕ) : (r+u*k)%2=r%2 := by
  rw [Nat.add_mod,Nat.mul_mod,eu,zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]

theorem walk {W : ℕ → Prop} {J u r : ℕ} (eu : u%2=0) (hr : J<r) (odd : r%2=1)
    (hit : W r) (step : ∀ x>J, x%2=1 → W x → W (x+u)) (k : ℕ) : W (r+u*k) := by
  induction k with
  | zero => simpa using hit
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact step _ (by omega) ((parity_add eu k).trans odd) ih

/-- A free even shift u and a shift v obtainable after some u-steps
    reach all sufficiently high odd inputs when gcd(v,u) divides two. -/
theorem odd_reach {W : ℕ → Prop} {J u v r : ℕ} (pu : 0<u) (pv : 0<v)
    (eu : u%2=0) (ev : v%2=0) (g : v.gcd u ∣ 2)
    (step : ∀ x>J, x%2=1 → W x → W (x+u))
    (extra : ∀ x>J, x%2=1 → W x → ∃ k, W (x+v+u*k))
    (hr : J<r) (odd : r%2=1) (hit : W r) : ∃ N, ∀ n≥N, n%2=1 → W n := by
  have many (i : ℕ) : ∃ j, W (r+v*i+u*j) := by
    induction i with
    | zero => exact ⟨0,by simpa using hit⟩
    | succ i ih =>
      obtain ⟨j,hj⟩ := ih
      have p : (r+v*i+u*j)%2=1 := by rw [parity_add eu,parity_add ev,odd]
      obtain ⟨k,hk⟩ := extra _ (by omega) p hj
      refine ⟨j+k,?_⟩
      rw [Nat.mul_succ,Nat.mul_add]
      rwa [show r+(v*i+v)+(u*j+u*k)=r+v*i+u*j+v+u*k by omega]
  have every (s : ℕ) (os : s%2=1) :
      ∃ x>J, x%2=1 ∧ W x ∧ x ≡ s [MOD u] := by
    have m : r ≡ s [MOD 2] := odd.trans os.symm
    obtain ⟨i,j,eq⟩ := align pv pu (m.of_dvd g)
    obtain ⟨k,hk⟩ := many i
    refine ⟨r+v*i+u*k,by omega,?_,hk,?_⟩
    · rw [parity_add eu,parity_add ev,odd]
    · rw [eq,Nat.add_assoc,←Nat.mul_add]
      exact ((Nat.modEq_iff_exists_eq_add (by omega : s ≤ s+u*(j+k))).mpr ⟨j+k,rfl⟩).symm
  have lift (k : ℕ) : ∃ N, ∀ n≥N, n%2=1 → n%u<k → W n := by
    induction k with
    | zero => exact ⟨0,fun _ _ _ e => by omega⟩
    | succ k ih =>
      obtain ⟨N,hN⟩ := ih
      by_cases os : k%2=1
      · obtain ⟨x,hx,ox,wx,mx⟩ := every k os
        refine ⟨N+x,?_⟩
        intro n hn on' small
        by_cases low : n%u<k
        · exact hN n (by omega) on' low
        have e : n%u=k := by omega
        have mn : n ≡ k [MOD u] := by
          unfold Nat.ModEq
          rw [←e,Nat.mod_mod]
        obtain ⟨i,hi⟩ := (Nat.modEq_iff_exists_eq_add (by omega : x≤n)).mp
            (mx.trans mn.symm)
        rw [hi]
        exact walk eu hx ox wx step i
      · refine ⟨N,?_⟩
        intro n hn on' small
        apply hN n hn on'
        have h : (n%u)%2=n%2 := Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero eu)
        omega
  obtain ⟨N,hN⟩ := lift u
  exact ⟨N,fun n hn p => hN n hn p (Nat.mod_lt _ pu)⟩

#print axioms align
#print axioms small_gcd
#print axioms odd_reach
end BCert.OddRow
