import BeltGeometry

/-! Facts about the six physical rows used in both subintervals. -/
namespace BCert.Late
open Counterflow
open Advance hiding count
open BCert.Advance.Fast (count)
open BCert.Row12.SecondStrip (sign signed)
variable {L : Field} {q r h a t z : Nat}

def tile (L : Field) (q r : Nat) : Surface where
  E a t z := L.E (6*q+2-a) (point q r t z)
  D a t z := L.D (6*q+2-a) (point q r t z)
  H a t z := L.H (6*q+2-a) (point q r t z)

theorem excluded (u : Temperature L) (p : Belt q r h)
    (ok : (below h a 1 z 2 1 && (a==1 || a==3) && z%2==0)=true) :
    ¬ (tile L q r).E a 1 z := by
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  have b := p.big
  have ⟨⟨e,c⟩,ez⟩ := ok
  have lv := lower p e
  have eq : count (6*q+2-a)-1 = mult q 1 2 := by unfold count mult;omega
  apply u.clear _ _ (by omega) (by omega)
  · rw [eq]
    exact lv
  exact (evenness p).trans ez

theorem closedD (u : Temperature L) (p : Belt q r h)
    (ok : gateAt h 3 2 z 0 = true) :
    sign ((tile L q r).D 3 2 z) (z%2==1) := by
  have b := p.big
  have e := exactQuot p ((Bool.and_eq_true _ _).mp ok).1
  have c := exactGate p ok
  have h' := p.band
  rw [show opening h 3=2 by unfold opening;omega,
    show mult q 2 2=2*q by unfold mult;omega] at e
  rw [e] at c
  let i := 6*q+2-3
  have bd : count (i-2) ≤ 2*q := by unfold count i;omega
  have prior (x : Nat) (lo : i*(2*q) ≤ x) : Regular L (i-1) x := by
    have dv := Nat.mul_le_mul_left (i-2) bd
    have sz : i*(2*q) = (i-2)*(2*q) + 2*(2*q) := by
      rw [← Nat.add_mul,Nat.sub_add_cancel (by unfold i;omega : 2 ≤ i)]
    apply u.even _ _ (by unfold i;omega) (by unfold i;omega)
    rw [show i-1-1=i-2 by omega]
    omega
  have pos : 0 < i := by unfold i;omega
  have lo : i*(2*q) ≤ point q r 2 z := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le pos).mp (Nat.le_of_eq e.symm)
  have hi : point q r 2 z < i*(2*q+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pos).mp (by change point q r 2 z / (6*q+2-3)<_;omega)
  apply signed
  rw [beq_iff_eq]
  change L.D i (point q r 2 z) ↔ _
  rw [toggleD u.law (by unfold i;omega : 3≤i) (by unfold i;omega) (by omega) c
    (by unfold i;omega) prior lo hi,evenness p]

theorem lowerPair (p : Belt q r h) (ok : below h 5 t z t 1=true) :
    (6*q+2-5)*count (6*q+2-5) + 1 ≤ point q r t z := by
  have ht := (of_decide_eq_true ok).2.1
  have b := p.big
  rw [show count (6*q+2-5)=mult q t t by unfold count mult;omega]
  exact lower p ok

theorem settled4 (u : Temperature L) (p : Belt q r h)
    (ok : below h 5 t z t 1=true) :
    Regular L (6*q+2-4) (point q r t z) := by
  have b := p.big
  apply u.even _ _ (by omega) (by omega)
  rw [show 6*q+2-4-1=6*q+2-5 by omega]
  exact lowerPair p ok

theorem fifthD (u : Temperature L) (p : Belt q r h)
    (ok : below h 5 t z t 1=true) :
    sign ((tile L q r).D 5 t z) (z%2==1) := by
  have b := p.big
  have z0 := lowerPair p ok
  have f := u.odd (6*q+2-5) (point q r t z) (by omega) (by omega) (by omega)
  rw [Regular,if_pos (by omega : (6*q+2-5)%2=1),evenness p] at f
  apply signed
  rw [beq_iff_eq]
  exact f.2.1

theorem vacant4 (u : Temperature L) (p : Belt q r h)
    (ok : (below h 5 t z t 1 && z%2==1)=true) :
    ¬(tile L q r).E 4 t z ∧ ¬(tile L q r).D 4 t z ∧ ¬(tile L q r).H 4 t z := by
  have b := p.big
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  exact evenOff (settled4 u p ok.1) (by omega) ((evenness p).trans ok.2)

theorem even4 (u : Temperature L) (p : Belt q r h)
    (ok : (below h 5 t z t 1 && z%2==0)=true) :
    let w := tile L q r
    (w.E 4 t z ↔ ¬w.E 4 (t+1) (z+4)) ∧
    (w.H 4 t z ↔ (point q r t z / (6*q+2-4))%2=1 ∧ ¬w.E 4 t z) ∧
    (w.D 4 t z ↔ ¬w.H 4 t z) := by
  have b := p.big
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  have ht := (of_decide_eq_true ok.1).2.1
  have a0 := evenOn (settled4 u p ok.1) (by omega) ((evenness p).trans ok.2)
  rw [EvenRule,older p (by decide) ht] at a0
  exact a0

#print axioms excluded
#print axioms closedD
#print axioms fifthD
#print axioms even4
end BCert.Late
