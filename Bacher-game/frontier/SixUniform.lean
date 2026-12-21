import ShapeFour
import PulseCheck
import EvenSeeds

/- A common period for all triples (p,6p,z), including all residues of z
   modulo p. Later it is shown optimal for the full extension test. -/
namespace BCert.Sixfold
open Fourfold Pulse
variable {L : Set Pos} {p z a m : ℕ}

noncomputable def signal (L : Set Pos) (p z k i : ℕ) :=
  code (row L p (k*p) (z+i*p))

private theorem drives (law : IsPSet L) (hp : 0<p) (hz : 0<z)
    {k : ℕ} (hk : 1<k)
    (input : ∀ i, signal L p z (k-1) i = m.testBit (i%a)) :
    Drives k a m (signal L p z k) := by
  intro i
  have lt : p<k*p := by simpa using Nat.mul_lt_mul_of_pos_right hk hp
  have top : k*p<z+(i+k)*p := by rw [Nat.add_mul];omega
  have low : z+(i+k)*p-k*p=z+i*p := by rw [Nat.add_mul];omega
  have near : z+(i+k)*p-p=z+(i+k-1)*p := by
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  unfold pulse
  rw [←input (i+k)]
  unfold signal
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff,code,decide_eq_true_eq,decide_eq_false_iff_not]
  rw [rule law hp lt top,near,low,show (k-1)*p=k*p-p by rw [Nat.sub_mul,Nat.one_mul],and_assoc]

private theorem locate (law : IsPSet L) (hp : 0<p) (hz : 13*p<z) :
    ∃ t, t≤54 ∧ ∀ n≥40, signal L p z 6 (t+n+192) = signal L p z 6 (t+n) := by
  obtain ⟨j,hj,u,hu,S⟩ := shape4 law hp hz
  have A (n : ℕ) : signal L p (z+j*p) 4 n = u.testBit (n%8) := by
    unfold signal
    rw [Nat.add_assoc,←Nat.add_mul]
    exact S n
  have H := drives (a:=8) (m:=u) law hp (show 0<z+j*p by omega) (by decide : 1<5) A
  obtain ⟨k,hk,v,hv,T⟩ := shape5 hu _ H
  let t := j+(32+k)
  have B (n : ℕ) : signal L p (z+t*p) 5 n = v.testBit (n%16) := by
    have E := T n
    unfold signal at E ⊢
    rw [Nat.add_mul (32+k),←Nat.add_assoc] at E
    unfold t
    rw [Nat.add_mul j,←Nat.add_assoc z (j*p)]
    exact E
  have G := drives (a:=16) (m:=v) law hp (show 0<z+t*p by omega) (by decide : 1<6) B
  refine ⟨t,by unfold t;omega,?_⟩
  intro n hn
  have F := step6 hv _ G hn
  unfold signal at F ⊢
  rw [Nat.add_assoc t n 192,Nat.add_mul t (n+192),Nat.add_mul t n,
    ← Nat.add_assoc,← Nat.add_assoc]
  exact F

theorem six_row (law : IsPSet L) (hp : 0<p) (hz : 107*p<z) :
    row L p (6*p) (z+192*p) ↔ row L p (6*p) z := by
  obtain ⟨t,ht,H⟩ := locate law hp (by omega : 13*p<z-94*p)
  have E := H (94-t) (by omega)
  unfold signal at E
  rw [Nat.add_sub_of_le (show t≤94 by omega)] at E
  rw [Nat.add_mul,show z-94*p+(94*p+192*p)=z+192*p by omega,
      show z-94*p+94*p=z by omega, Bool.eq_iff_iff] at E
  simpa only [code,decide_eq_true_eq] using E

theorem six (hp : 0<p) (hz : 107*p<z) :
    EvenSeeds.Fresh p 6 (z+192*p) ↔ EvenSeeds.Fresh p 6 z := by
  obtain ⟨L,law⟩ := exists_game
  have A := PairWindow.shift_pair law hp (show 0<z by omega) 96
  have B := PairWindow.shift_pair law (show 0<6*p by omega) (show 0<z by omega) 16
  rw [show 2*p*96=192*p by omega] at A
  rw [show 2*(6*p)*16=192*p by omega] at B
  rw [EvenSeeds.criterion law hp (by decide) (by decide) (by omega),
      EvenSeeds.criterion law hp (by decide) (by decide) (by omega),
      show p*6=6*p by omega,A,B,six_row law hp hz]

#print axioms six_row
#print axioms six
end BCert.Sixfold
