import FourPrices

/-!
The remaining residue class i=3p+4. In the game p=2⌊k/3⌋
and the last observation is made at even quotient p+2.
-/
namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}


structure Near (L : Field) (i p : Nat) : Prop extends Back L i (p+2) where
  idx : i=3*p+4
  big : 16≤p
  above : Top L (i-2) (p+2)
  middleGrid : Bridge L (i-5) p

namespace Near

def now (i p s : Nat) := i*p+2*s
def lag (i p s : Nat) := i*p+2*s-i
def before (i p s : Nat) := i*p+2*s-2*i+4
def lowAt (i p s : Nat) := i*p+2*s-3*i+6

def shade (L : Field) (i p : Nat) : Word := fun s => E L (i-5) (lag i p s)
def mark (L : Field) (i p : Nat) : Word := fun s => E L (i-3) (lag i p s+2)
def watch (L : Field) (i p : Nat) : Word := fun s => E L (i-4) (lag i p s+2)
def traceBit (L : Field) (i p : Nat) : Word := fun s => D L (i-5) (lowAt i p s)
def sampleBit (L : Field) (i p : Nat) : Word := fun s => E L (i-2) (before i p s)

theorem size (Q : Near L i p) : 16≤p ∧ p%2=0 ∧ 52≤i ∧ 16*i≤i*p ∧ (i*p)%2=0 := by
  have h := Q.big
  have w := Q.idx
  refine ⟨h,Q.middleGrid.ep,by omega,?_,?_⟩
  · rw [Nat.mul_comm 16];exact Nat.mul_le_mul_left _ h
  rw [Nat.mul_mod,Q.middleGrid.ep];simp

theorem origin (Q : Near L i p) (s : Nat) :
    shade L i p s ↔ flat L (i-5) p (p+s-2) := by
  have h := Q.size
  have g := Q.idx
  unfold shade flat lag
  rw [Nat.sub_mul,show i*p+2*s-i=i*p-5*p+2*(p+s-2) by omega]

theorem earlierShade (Q : Near L i p) (R : Laws L)
    (le : j≤s) (hi : 2*s≤p+2) (one : shade L i p s) : shade L i p j := by
  have h := Q.size
  have g := Q.idx
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases eq : j=s
    · rwa [eq]
    apply ih (s-1) (by omega) (by omega) (by omega)
    rw [Q.origin] at one ⊢
    rw [show p+(s-1)-2=p+s-2-1 by omega]
    apply Classical.byContradiction
    intro no
    have := (Q.middleGrid.toEdgeZone.demand R (by omega) (by omega) no one).2
    omega

/-- A nonempty prefix forces a last isolated one followed by
    a long terminal stretch of zeros in the lower word. -/
def tailTest (A T : Word) (p : Nat) :=
  ∃ x, 2≤x ∧ 2*x≤p+2 ∧ T (x-2) ∧ spike A x ∧ quiet A x (p-2)

theorem tail (Q : Near L i p) (R : Laws L)
    (hi : 2*s≤p+2) (one : shade L i p s) :
    tailTest (control L (i-5) p) (witnessRow L (i-5) p) p := by
  have h := Q.size
  have g := Q.idx
  have u := (Q.origin 0).mp (Q.earlierShade R (by omega) hi one)
  obtain ⟨j,lo,_,up,t,f,v⟩ := Q.middleGrid.toEdgeZone.flatTrace R Q.middleGrid.earlier
    (by omega) u
  exact ⟨j,lo,up,t,f,v⟩

theorem read (Q : Near L i p) (lo : 1≤s) (hi : 2*s≤p) :
    beam L i (p+2) s ↔ E L (i-2) (now i p s) := by
  have w := Q.idx
  have h := Q.big
  have n := Q.toTop
  have f : 2*s<i := by omega
  constructor
  · intro g
    simpa only [priorSite,now,Nat.add_sub_cancel] using n.read_north lo f g
  intro e
  apply (n.light lo f).mp
  have u := (n.tile lo f).lag
  apply u.2.1.mpr
  refine ⟨?_,fun v => u.1.mp v ?_⟩
  · apply oddRange (by omega) (by omega) Q.evenB
    · rw [n.cast];omega
    rw [n.cast,Nat.mul_sub,Nat.mul_one]
    have t := Nat.mul_le_mul_left (i-2) (by omega : 1≤p+2)
    omega
  rw [show site i (p+2) s-2-(i-2)=site i (p+2) s-i by omega,n.old]
  exact e

#print axioms origin
#print axioms earlierShade
#print axioms tail
#print axioms read
end Near
end BCert.Advance.Fast
