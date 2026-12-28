import Partners

/-!
When an odd index has no late partner, a subsequence of the
four-pile row is forced by the two-pile game. A determinant
certificate identifies the retained sites without using that row.
-/
namespace BCert.Row12.UnitRows
open Progression
open PairWindow (pair)
variable {L : Set Pos} {k r : ℕ}

def Marked (L : Set Pos) (k r : ℕ) : Prop :=
  0<r ∧ r<k ∧ r.Coprime k ∧ (pair k r ∈ L ↔ r%2=1)

/-- The certificate coefficient of r is even precisely at marked sites. -/
theorem markDet (law : IsPSet L) (odd : k%2=1)
    (pr : 0<r) (rk : r<k) (u : r.Coprime k) :
    ∃ a b : ℕ, a ≤ k ∧ b < r ∧ a*r=b*k+1 ∧ (Marked L k r ↔ a%2=0) := by
  have g : PairWindow.primitive k r := by
    intro c ck cr
    have h := Nat.dvd_gcd cr ck
    rw [show Nat.gcd r k=1 from u] at h
    exact Nat.dvd_one.mp h
  obtain ⟨a,b,ak,br,det,win⟩ := PairWindow.certificate law 1 (by decide)
    k r (by omega) pr g
  refine ⟨a,b,ak,br,det,?_⟩
  rw [Nat.one_mul,Nat.one_mul] at win
  have reduce : Marked L k r ↔ (pair k r ∈ L ↔ r%2=1) :=
    ⟨fun x => x.2.2.2,fun h => ⟨pr,rk,u,h⟩⟩
  rw [reduce,win,PairWindow.flag,if_neg (show k%2≠0 by omega)]
  split <;> omega

theorem toggle (law : IsPSet L) (pk : 0<k) (pr : 0<r) :
    (pair k (r+k) ∈ L ↔ pair k r ∉ L) ∧
    (Probe L 1 k (r+k) ↔ ¬Probe L 1 k r) := by
  refine ⟨by rw [PairWindow.swap,PairWindow.subtract law r k pr pk,PairWindow.swap],?_⟩
  have late : T (2*k) ≤ 2*(spot 1 k r) := by
    simpa only [Nat.one_mul] using (spot_late (r:=r) (by decide : 0<1) pk)
  have h := (compare law pk late).2
  unfold E P at h
  simp only [← Nat.mul_assoc 2 2,show (2:ℕ)*2=4 by decide] at h
  rw [show spot 1 k r+k=spot 1 k (r+k) by unfold spot;omega] at h
  simpa only [Probe,spot,Nat.one_mul] using h

theorem forced (law : IsPSet L) (odd : k%2=1) (miss : ¬Partner k)
    (mk : Marked L k r) : Probe L 1 k r ↔ r%2=0 := by
  obtain ⟨pr,rk,u,mk⟩ := mk
  have pk : 0<k := by omega
  have no := mt (localTest law pk).mpr miss
  constructor
  · intro bit
    by_contra h
    have o : r%2=1 := by omega
    exact no ⟨r,pr,o,u,mk.mpr o,bit⟩
  intro even
  by_contra bit
  have eq : r+k ≡ r [MOD k] := by
    change (r+k)%k=r%k
    rw [Nat.add_mod_right]
  obtain ⟨p,b⟩ := toggle law pk pr
  exact no ⟨r+k,by omega,by omega,eq.gcd_eq.trans u,
    p.mpr (fun x => by have := mk.mp x;omega),b.mpr bit⟩

#print axioms markDet
#print axioms toggle
#print axioms forced
end BCert.Row12.UnitRows
