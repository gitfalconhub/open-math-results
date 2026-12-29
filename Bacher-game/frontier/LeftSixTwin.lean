import LeftSixProfile
import Left30Game

/-!
Lift the common six-label progression to prime towers, following
FlowLine. The nine lower-row conditions have now been discharged.
-/
namespace BCert.Row12.Neighbors.Six
open Progression BCert.Counterflow.FixedPair
variable {L : Set Pos} {k N r a x : ℕ}


theorem Center.west (law : IsPSet L) (cx : Center L x N)
    (fit : a+9≤N) (md : a%120=26) :
    Ends.atHeap L (60*x+59-2) ((60*x+59)/3+a-1) := by
  have big := cx.big
  have six := cx.six
  have h := Center.force law cx (by unfold label;decide : label 3 20) (by decide)
    cx.third (((60*x+59)/3+a-1)/3) 1 (a-1)
    (by omega) (by omega) (by unfold ix;omega) (by unfold ix;omega)
  rw [show 3*ix 20 x=60*x+59-2 by unfold ix;omega,
    show 3*(((60*x+59)/3+a-1)/3)=(60*x+59)/3+a-1 by omega] at h
  rw [←Early.fast_probe law (by omega) (by omega)] at h
  exact h.mpr (by omega)

structure Twin (L : Set Pos) (k N : ℕ) : Prop where
  tracks : Tracks L k N
  residue : k%360=359
  forced : ∀ a, a+9≤N → a%120=26 →
    retained L k (a+3) ∧ retained L k (a+7) ∧
      (Travel.sample L k (k/3-2) (a+9) → ¬Travel.sample L k (k/3-2) (a+10))
theorem twinProgression (law : IsPSet L) (none : ¬Family) (N : ℕ) :
    ∃ b M c : ℕ, 0 < M ∧ b.Coprime M ∧
      ∀ k, c < k → k ≡ b [MOD M] → Twin L k N := by
  obtain ⟨s,ready⟩ := allRows law none N
  have odd : (2*s.a+1).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  refine ⟨2*s.a+1,2*s.m,2*s.a+1+2*s.cut,Nat.mul_pos (by decide) s.pos,
    Nat.Coprime.mul_right odd s.right,?_⟩
  intro k gt eq
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 2*s.a+1 ≤ k)).mp eq.symm
  have shape : k=2*(s.a+s.m*j)+1 := by rw [hj];ring
  have mem : s.has (s.a+s.m*j) :=
    ⟨by omega,Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl⟩
  obtain ⟨tr,x,hx,cx⟩ := ready _ mem
  have sx := cx.six
  refine ⟨by rw [shape];exact tr,by omega,?_⟩
  intro a fit md
  rw [show k=60*x+59 by omega]
  have ready := cx.profile law fit md
  rw [←shape,show k=60*x+59 by omega] at tr
  have pair := ordinary law tr (by omega) fit (by omega) ready
  exact ⟨Counterflow.WestPair.game law tr (by omega) fit (by omega) ready (cx.west law fit md),
    pair⟩

theorem twinPrimes (law : IsPSet L) (none : ¬Family) (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%360=359 ∧
      ∀ j : ℕ, Twin L (p^(d*j+1)) N := by
  obtain ⟨b,M,c,pos,unit,h⟩ := twinProgression law none N
  refine ⟨M.totient,Nat.totient_pos.mpr pos,fun u => ?_⟩
  obtain ⟨p,gt,hp,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (c+u) pos.ne' unit
  have up : p.Coprime M := eq.gcd_eq.trans unit
  refine ⟨p,by omega,hp,(h p (by omega) eq).residue,fun j => ?_⟩
  have pp : p≤p^(M.totient*j+1) := Nat.le_self_pow (by omega) _
  have e := ((Nat.ModEq.pow_totient up).pow j).mul_right p
  rw [← pow_mul,one_pow,one_mul,← pow_succ] at e
  exact h _ (by omega) (e.trans eq)


theorem Twin.passage (al : Twin L k N) (fit : r≤N) (md : r%120=35) :
    retained L k (r-6) ∧ retained L k (r-2) ∧
    (Travel.sample L k (k/3-2) r → ¬Travel.sample L k (k/3-2) (r+1)) := by
  have h := al.forced (r-9) (by omega) (by omega)
  rwa [show r-9+3=r-6 by omega,show r-9+7=r-2 by omega,
    show r-9+9=r by omega,show r-9+10=r+1 by omega] at h

#print axioms Center.west
#print axioms twinProgression
#print axioms twinPrimes
#print axioms Twin.passage
end BCert.Row12.Neighbors.Six
