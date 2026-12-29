import PinBand
import PinArithmetic

/-! An alternative to divisibility alignment. A mark of n in
a second large row u forces the crossed mixed bit at r=2n−2
for k=2u+1. The same class can supply both missing-hit hypotheses. -/
namespace BCert.Row12.Falling
open Progression UnitRows Early BCert.Row12.LeftCertificate.Pin
variable {L : Set Pos} {n k r u : ℕ}

theorem cross_low (law : IsPSet L) (hn : 2 ≤ n)
    (small : (2*(2*n-2)+20)^2 ≤ 2*(2*u+1+1))
    (low : ¬Probe L 1 (2*n) (2*u)) (openQ : u/n%2=1) :
    LeftCertificate.Pin.mixed L (2*(2*u+1+1)) (2*n-2) 4 4 := by
  let i := 4*n
  have hi : 0 < i := by omega
  have ready : T i ≤ 4*u := by
    have sm := Nat.mul_le_mul (show i ≤ 2*(2*n-2)+20 by omega)
      (show i+2 ≤ 2*(2*n-2)+20 by omega)
    rw [sq] at small
    rw [Nat.mul_add,Nat.mul_two] at sm
    unfold T
    rw [if_neg (by omega),sq]
    omega
  have shift (b : ℕ) : E L i (4*u+2*i*b) ↔ E L i (4*u) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (shifts law hi (by omega : T i ≤ 4*u+2*i*b)).1.trans ih
  have off : ¬E L i (4*u) := by
    intro h
    apply low
    apply (Travel.sample_final L (2*n) (2*u)).mp
    change E L (2*(2*n)) (Travel.slot (2*n) (2*n+1) (2*u))
    rw [show 2*(2*n)=i by omega,
      show Travel.slot (2*n) (2*n+1) (2*u)=4*u+2*i*(2*n+1) by unfold Travel.slot i;ring]
    exact (shift _).mpr h
  have q : (4*u)/i=u/n := Nat.mul_div_mul_left u n (by decide : 0<4)
  have p := tail law hi ready
  rw [Phase,if_neg (by omega),if_neg (by omega),q] at p
  unfold LeftCertificate.Pin.mixed
  rw [show 2*(2*n-2)-4+4+4=i by omega,show 2*(2*u+1+1)-4=4*u by omega]
  exact p.2.1.mpr ⟨openQ,off⟩

theorem swapped_pin (law : IsPSet L) (hn : 2 ≤ n)
    (odd : n%2=1) (hu : u%2=1) (small : (2*(2*n-2)+20)^2 ≤ 2*(2*u+1+1))
    (miss : ¬Hit L 2 n) (mark : Marked L u n) (openQ : u/n%2=1) :
    LeftCertificate.Pin.mixed L (2*(2*u+1+1)) (2*n-2) 4 4 := by
  have pair : PairWindow.pair n u ∈ L := by
    rw [PairWindow.swap]
    exact mark.2.2.2.mpr odd
  have low : ¬Probe L 1 (2*n) (2*u) := by
    intro hit
    exact miss ⟨u,by omega,hu,mark.2.2.1.symm,pair,(rescale L 2 n u).mpr hit⟩
  exact cross_low law hn small low openQ

theorem prescribed_at (law : IsPSet L) (odd : k%2=1) (miss : ¬Hit L 1 k)
    (mk : Marked L k r) : Probe L 1 k r ↔ r%2=0 := by
  obtain ⟨pr,_,u,mk⟩ := mk
  constructor
  · intro bit
    by_contra h
    have o : r%2=1 := by omega
    exact miss ⟨r,pr,o,u,mk.mpr o,bit⟩
  intro even
  by_contra bit
  have eq : r+k ≡ r [MOD k] := Nat.add_mod_right _ _
  obtain ⟨p,b⟩ := toggle law (by omega : 0<k) pr
  exact miss ⟨r+k,by omega,by omega,eq.gcd_eq.trans u,
    p.mpr (fun x => by have := mk.mp x;omega),b.mpr bit⟩

#print axioms cross_low
#print axioms swapped_pin
#print axioms prescribed_at
end BCert.Row12.Falling
