import EarlyDiagonal

namespace BCert.Advance.Fast
open Field
variable {L : Field} {i b r t x : Nat}

structure Back (L : Field) (i b : Nat) : Prop extends Top L i b where
  older : ∀ j ≥ (i-5)*(b-2), Regular L (i-6) j
  corner : i+6 ≤ 3*b → ∀ j ≥ (i-5)*(b-2), Regular L (i-5) j

theorem Back.source (p : Back L i b) (R : Laws L)
    (lo : (i-5)*(b-2)≤t) (hi : t<(i-5)*(b-1) ∨ i+6≤3*b)
    (ot : t%2=1) : D L (i-5) t := by
  have g := p.large
  have h := p.even
  have eb := p.evenB
  have up := p.upper
  have l := p.low
  rcases hi with high|yes
  · apply (toggleD R (by omega : 3≤i-5) (by omega) (by omega : 4≤b-2)
      (by omega) (by omega) p.older lo ?_).mpr ot
    rwa [show b-2+1=b-1 by omega]
  have phase := p.corner yes t lo
  rw [Regular,if_pos (by omega : (i-5)%2=1)] at phase
  exact phase.2.1.mpr ot

def priorSite (i b r : Nat) := i*(b-2)+2*r
def lagSite (i b r : Nat) := i*(b-3)+2*r

theorem Top.old_eq (p : Top L i b) (r : Nat) : site i b r-i=priorSite i b r := p.old r

theorem Top.site_lag (p : Top L i b) (r : Nat) :
    priorSite i b r-i=lagSite i b r := by
  have u := p.size
  unfold priorSite lagSite
  rw [Nat.mul_sub,Nat.mul_one] at u
  rw [Nat.mul_sub,Nat.mul_sub]
  omega

theorem Back.C (p : Back L i b) (R : Laws L)
    (lo : 2*r+3*b ≥ i+9) (fit : 2*(r+b-1) ≤ i)
    (a : lagSite i b r-5 ≤ t) (u : t ≤ lagSite i b r-3)
    (odd : t%2=1) : D L (i-5) t := by
  have h := p.large
  have g := p.size
  have j := p.low
  have w := p.upper
  unfold lagSite at a u
  simp only [Nat.mul_sub,Nat.mul_one] at g a u
  apply p.source R _ _ odd <;>
    simp only [Nat.sub_mul,Nat.mul_sub,Nat.mul_one] <;> omega

theorem Back.earlier (p : Back L i b) (R : Laws L)
    (lo : 2*r+3*b ≥ i+9) (fit : 2*(r+b-1) ≤ i) :
    ¬E L (i-1) (lagSite i b r) := by
  have h := p.large
  have g := p.size
  have j := p.low
  have w := p.upper
  have eb := p.evenB
  have u := p.lower
  have ev : (lagSite i b r)%2=0 := by
    have z : (i*(b-3))%2=0 := by rw [Nat.mul_mod,p.even];simp
    unfold lagSite;omega
  rw [Nat.mul_sub,Nat.mul_one] at g
  have y : lagSite i b r = i*b-i*3+2*r := by unfold lagSite;rw [Nat.mul_sub]
  refine closeLag R (by omega) (by omega) (p.C R lo fit (by omega) (by omega) (by omega))
    (p.C R lo fit (by omega) (by omega) (by omega)) ?_ ?_ ?_ ?_ ?_
  all_goals
    first | apply q0 (b:=b-2) (by omega)
          | apply q1 (b:=b-3) (by omega)
    all_goals
      simp only [Nat.mul_succ,Nat.sub_mul,Nat.mul_sub]
      omega

theorem Back.exclusion (p : Back L i b) (R : Laws L)
    (lo : 2*r+3*b ≥ i+9) (fit : 2*(r+b-1) ≤ i)
    (one : E L (i-1) (priorSite i b r)) : ¬E L (i-2) (priorSite i b r-2) := by
  have h := p.large
  have g := p.size
  have j := p.low
  have w := p.upper
  have eb := p.evenB
  rw [Nat.mul_sub,Nat.mul_one] at g
  have y : priorSite i b r = i*b-i*2+2*r := by unfold priorSite;rw [Nat.mul_sub]
  have z := p.earlier R lo fit
  rw [← p.toTop.site_lag] at z
  apply emptyWest R (by omega) (by omega) _ z one
  apply q0 (b:=b-2) (by omega) <;>
    simp only [Nat.mul_succ,Nat.sub_mul,Nat.mul_sub] <;> omega

#print axioms Back.source
#print axioms Back.earlier
#print axioms Back.exclusion
end BCert.Advance.Fast
