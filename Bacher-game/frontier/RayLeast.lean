import RayClock19
import Mathlib.Data.Nat.Prime.Basic

/- An exact-period criterion. One accepted input and a rejection at every
   prime-index shortening suffice. No period-length Boolean table is needed. -/
namespace BCert.EvenRay

private theorem jumps {f : ℕ → Prop} {s t n : ℕ}
    (per : ∀ n≥s, f (n+t) ↔ f n) (hn : s≤n) (r : ℕ) : f (n+t*r) ↔ f n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,per _ (by omega),ih]

theorem least_clock {f : ℕ → Prop} {s t j : ℕ} (pt : 0<t)
    (per : ∀ n≥s, f (n+t) ↔ f n) (hj : s≤j) (ok : f j)
    (no : ∀ q : ℕ, q.Prime → q ∣ t → ¬ f (j+t/q)) (p : ℕ) :
    (∃ N, ∀ n≥N, f (n+p) ↔ f n) ↔ t ∣ p := by
  classical
  constructor
  · intro hp
    let E (z : ℕ) := ∃ N, ∀ n≥N, f (n+z) ↔ f n
    have found : ∃ z, 0<z ∧ E z := ⟨t,pt,s,per⟩
    let m := Nat.find found
    have sm : 0 < m ∧ E m := Nat.find_spec found
    have pm := sm.1
    obtain ⟨M,step⟩ := sm.2
    have divides (z : ℕ) (hz : E z) : m ∣ z := by
      induction z using Nat.strong_induction_on with
      | h z ih =>
        by_cases ze : z=0
        · simp [ze]
        have le : m≤z := Nat.find_min' found ⟨by omega,hz⟩
        obtain ⟨N,go⟩ := hz
        have lower : E (z-m) := by
          refine ⟨M+N,?_⟩
          intro i hi
          have e := step (i+(z-m)) (by omega)
          rw [Nat.add_assoc,Nat.sub_add_cancel le] at e
          exact e.symm.trans (go i (by omega))
        have small := ih (z-m) (by omega) lower
        have d := Nat.dvd_add small (dvd_refl m)
        rwa [Nat.sub_add_cancel le] at d
    obtain ⟨k,hk⟩ := divides t ⟨s,per⟩
    have one : k=1 := by
      by_contra ne
      have prime := Nat.minFac_prime ne
      obtain ⟨r,hr⟩ := Nat.minFac_dvd k
      have eq : t=k.minFac*(m*r) := by
        calc
          t = m*k := hk
          _ = m*(k.minFac*r) := congrArg (m*·) hr
          _ = k.minFac*(m*r) := Nat.mul_left_comm _ _ _
      apply no k.minFac prime ⟨m*r,eq⟩
      have quotient : t / k.minFac = m*r := by
        rw [eq,Nat.mul_div_cancel_left _ prime.pos]
      rw [quotient]
      have high : M≤j+t*M := by have := Nat.le_mul_of_pos_left M pt; omega
      have h := (jumps step high r).mpr ((jumps per hj M).mpr ok)
      rw [show j+t*M+m*r=j+m*r+t*M by omega] at h
      exact (jumps per (by omega : s≤j+m*r) M).mp h
    rw [one,Nat.mul_one] at hk
    rw [hk]
    exact divides p hp
  · rintro ⟨k,rfl⟩
    exact ⟨s,fun _ hn => jumps per hn k⟩

private theorem at412 {L : Set Pos} (law : IsPSet L) :
    triple L 14 19 412 := (fourteen_nineteen law (by decide : 0<412)).mpr (by decide)

theorem least_triple {L : Set Pos} (law : IsPSet L) (p : ℕ) :
    (∃ N, ∀ n≥N, triple L 14 19 (n+p) ↔ triple L 14 19 n) ↔ 160 ∣ p := by
  refine least_clock (f:=triple L 14 19) (s:=398) (t:=160) (j:=412)
    (by decide) (fun _ hn => clock1419 law hn) (by decide) (at412 law) ?_ p
  intro q pq dq
  rw [show 160=2^5*5 by decide,pq.dvd_mul] at dq
  have cases : q=2 ∨ q=5 := by
    rcases dq with d|d
    · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 2)).mp
        (pq.dvd_of_dvd_pow d)).resolve_left pq.ne_one)
    · exact Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp d).resolve_left pq.ne_one)
  rw [fourteen_nineteen law (Nat.lt_of_lt_of_le (by decide : 0<412) (Nat.le_add_right 412 (160/q)))]
  rcases cases with rfl|rfl <;> decide

#print axioms least_clock
#print axioms least_triple
end BCert.EvenRay
