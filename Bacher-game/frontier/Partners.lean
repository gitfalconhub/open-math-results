import CommonPrime

/-!
In the graph on odd indices k, a late partner for k is any odd
coprime q beyond the row threshold with {1,2,4k,4q} good.
No guess about the existence of late partners is needed to merge them.
-/
namespace BCert.Row12.UnitRows
open Progression
variable {L : Set Pos} {k q : ℕ}

def floorAt (k : ℕ) : ℕ := 2*k^2+k+1

def Partner (k : ℕ) : Prop :=
  ∃ q, floorAt k ≤ q ∧ q%2=1 ∧ q.Coprime k ∧ Good (members [4*q,4*k,2,1])

/-- One late partner, possibly composite, suffices to produce a hit. -/
theorem hit_of_partner (law : IsPSet L) (pk : 0<k)
    (h : Partner k) : Hit L 1 k := by
  obtain ⟨q,big,odd,u,good⟩ := h
  have bound : Start k ≤ 4*q := by
    rw [start_eq]
    unfold floorAt at big
    omega
  have pq : 0<q := by omega
  refine ⟨q,pq,odd,u,(test law (by decide : 0<1) pk pq).mp ?_⟩
  have late := (repeat_add pk bound (k+1)).mpr good
  rw [Nat.one_mul,Nat.one_mul,show 4*spot 1 k q=4*q+8*k*(k+1) by unfold spot;ring]
  exact late

theorem partner_of_hit (law : IsPSet L) (pk : 0<k)
    (h : Hit L 1 k) : Partner k := by
  obtain ⟨r,pr,o,u,both⟩ := h
  have good := (test law (by decide : 0<1) pk pr).mpr both
  rw [Nat.one_mul,Nat.one_mul] at good
  have same : spot 1 k r ≡ r [MOD 2*k] :=
    Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have big : floorAt k ≤ spot 1 k r := by
    unfold floorAt spot
    ring_nf
    omega
  exact ⟨spot 1 k r,big,(same.of_mul_right k).trans (show r ≡ 1 [MOD 2] from o),(same.of_mul_left 2).gcd_eq.trans u,good⟩

theorem localTest (law : IsPSet L) (pk : 0<k) :
    Partner k ↔ Hit L 1 k :=
  ⟨hit_of_partner law pk,partner_of_hit law pk⟩

/-- One block of length 2k in the last index suffices. -/
theorem shortWindow (pk : 0<k) :
    Partner k ↔ ∃ r, 0<r ∧ r<2*k ∧ r%2=1 ∧ r.Coprime k ∧
      Good (members [4*spot 1 k r,4*k,2,1]) := by
  obtain ⟨L,law⟩ := exists_game
  rw [localTest law pk]
  constructor
  · rintro ⟨r,pr,o,u,both⟩
    let v := r%(2*k)
    have eq : v ≡ r [MOD 2*k] := by
      change (r%(2*k))%(2*k)=r%(2*k)
      rw [Nat.mod_mod]
    have ov : v%2=1 := (eq.of_mul_right k).trans (show r ≡ 1 [MOD 2] from o)
    refine ⟨v,by omega,Nat.mod_lt r (by omega),ov,(eq.of_mul_left 2).gcd_eq.trans u,?_⟩
    have A := (test law (by decide : 0<1) pk pr).mpr both
    rw [Nat.one_mul,Nat.one_mul] at A
    obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add (show v ≤ r from Nat.mod_le _ _)).mp eq
    have bound := spot_late (r:=v) (by decide : 0<1) pk
    rw [Nat.one_mul,Nat.one_mul] at bound
    rw [show 4*spot 1 k r = 4*spot 1 k v+8*k*j by
      unfold spot
      rw [hj]
      ring] at A
    exact (repeat_add pk (by unfold Start;omega) j).mp A
  rintro ⟨r,pr,_,o,u,h⟩
  refine ⟨r,pr,o,u,(test law (by decide : 0<1) pk pr).mp ?_⟩
  rwa [Nat.one_mul,Nat.one_mul]

/-- Each index may have a different witness. Merge all of them into
    a common prime partner, as large as prescribed. -/
theorem mergePartners (K : Finset ℕ)
    (units : ∀ i∈K, ∀ j∈K, i≠j → Nat.Coprime i j)
    (all : ∀ k∈K, k%2=1 ∧ Partner k) (b : ℕ) :
    ∃ q > b, q.Prime ∧ ∀ k∈K, k<q ∧ Good (members [4*q,4*k,2,1]) := by
  obtain ⟨L,law⟩ := exists_game
  have hits (k : ℕ) (hk : k∈K) : k%2=1 ∧ Hit L 1 k := by
    obtain ⟨o,p⟩ := all k hk
    exact ⟨o,hit_of_partner law (by omega) p⟩
  simpa only [Nat.one_mul] using commonPrime law (by decide : 0<1) K units hits b

/-- A single late partner at every sufficiently large prime implies an
    infinite prime sequence with all the required two-addition tests. -/
theorem primeReduction (b : ℕ)
    (h : ∀ p, b<p → p.Prime → Partner p) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, b<f i ∧ (f i).Prime) ∧
      ∀ i j, i<j → Good (members [4*f j,4*f i,2,1]) := by
  obtain ⟨L,law⟩ := exists_game
  have hit (p : ℕ) (lt : b<p) (pr : p.Prime) : Hit L 1 p :=
    hit_of_partner law pr.pos (h p lt pr)
  simpa only [Nat.one_mul] using primeLadder law (by decide : 0<1) b hit

/-- Failure would force a whole reduced subprogression of indices
    with no late partner. Such a subprogression contains arbitrarily
    large primes by Course.primes. -/
theorem emptyCourse (none : ¬Family) (s : Course) :
    ∃ t : Course, t.finer s ∧ ∀ k, t.has k → ¬Partner k := by
  obtain ⟨L,law⟩ := exists_game
  obtain ⟨t,sub,miss⟩ := commonMiss law s (fun _ => True) {1} (by simp)
    (fun d hd x => none (Ladder.family (by simp at hd;omega) x))
  refine ⟨t,sub,?_⟩
  intro k hk h
  exact miss 1 (by simp) k hk trivial (hit_of_partner law (by have := hk.1;omega) h)

#print axioms hit_of_partner
#print axioms partner_of_hit
#print axioms localTest
#print axioms shortWindow
#print axioms mergePartners
#print axioms primeReduction
#print axioms emptyCourse
end BCert.Row12.UnitRows
