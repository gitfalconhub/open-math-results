import MirrorRows
import TwinMarks

/-!
The forced positive pin at distance d in row d*n. Its two-pile
certificate is the even inverse n−1 of n−1 modulo the odd index n.
-/
namespace BCert.Row12.Falling
open Progression
open UnitRows
variable {L : Set Pos} {d n i : ℕ}

/-- Moving the common scale into both indices leaves the late probe unchanged. -/
theorem rescale (L : Set Pos) (d n i : ℕ) :
    Probe L d n i ↔ Probe L 1 (d*n) (d*i) := by
  unfold Probe
  simp only [Nat.one_mul]
  rw [show d*(i+2*n*(d*n+1))=d*i+2*(d*n)*(d*n+1) by ring]

theorem last_pin (law : IsPSet L) (pd : 0<d) (hn : 2≤n) (odd : n%2=1)
    (miss : ¬Hit L d n) : Probe L 1 (d*n) (d*n-d) := by
  have u : (n-1).Coprime n :=
    (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
  have pm : n-1+1 ≡ 0 [MOD n] := by
    rw [Nat.sub_add_cancel (by omega : 1≤n)]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have inv : (n-1)*(n-1) ≡ 1 [MOD n] := by
    have v := pm.mul_left (n-1)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_zero] at v
    apply Nat.ModEq.add_right_cancel' (n-1)
    rw [Nat.add_comm 1]
    exact v.trans pm.symm
  have mark := Ends.certified law odd (by omega : 0<n-1) (by omega) u
    (by omega : (n-1)%2=0) (by omega) (by omega) inv
  have prev : PairWindow.pair n (n-1) ∉ L := fun h => by
    have := mark.2.2.2.mp h
    omega
  have pos : 0<d*(n-1) := Nat.mul_pos pd (by omega)
  rw [show d*n-d=d*(n-1) by rw [Nat.mul_sub,Nat.mul_one]]
  by_contra empty
  have unit : (n-1+n).Coprime n := by
    have eq : n-1+n ≡ n-1 [MOD n] := by
      change (n-1+n)%n=(n-1)%n
      rw [Nat.add_mod_right]
    exact eq.gcd_eq.trans u
  apply miss
  refine ⟨n-1+n,by omega,by omega,unit,(toggle law (by omega) (by omega)).1.mpr prev,?_⟩
  rw [rescale,Nat.mul_add]
  exact (toggle law (Nat.mul_pos pd (by omega)) pos).2.mpr empty

/-- A positive arithmetic density of distance-d pins at odd coindices. -/
theorem pin_class (law : IsPSet L) (none : ¬Family) (pd : 0<d) (s : Course) :
    ∃ t : Course, t.finer s ∧
      ∀ n, t.has n → 2≤n → Probe L 1 (d*n) (d*n-d) := by
  have pos : ∀ e ∈ ({d} : Finset ℕ), 0<e := by simpa using pd
  obtain ⟨t,sub,h⟩ := commonMiss law s (fun _ => True) {d} pos
    (fun e he x => none (Ladder.family (pos e he) x))
  exact ⟨t,sub,fun n h' hn =>
    last_pin law pd hn h'.2.1 (h d (by simp) n h' trivial)⟩

#print axioms rescale
#print axioms last_pin
#print axioms pin_class
end BCert.Row12.Falling
