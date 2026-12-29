import FastStrip
import DropTrace

namespace BCert.Advance.Fast
open Field BCert.Window BCert.Window.Directed
variable {L : Field} {i b r : Nat}

def endRead (L : Field) (i b : Nat) : Word := fun r => E L i (i*b+2*r)

def beam (L : Field) (i b : Nat) : Word := fun r =>
  2*(r+b-2)<i-2 ∧ endRead L (i-2) b (r+b-2)

def setAt (L : Field) (i b : Nat) : Word := fun r => H L i (site i b r-1)

def nextAt (L : Field) (i b : Nat) : Word := fun r => E L i (site i b r-1)

theorem Top.update (p : Top L i b) (R : Laws L) (hr : 1≤r) (fit : 2*r<i) :
    endRead L i b r ↔ endRead L i (b-2) r ∨ setAt L i b r ∨ nextAt L i b r := by
  unfold endRead
  rw [p.final,(p.tile hr fit).step R,p.old]
  rfl

theorem Top.lit (p : Top L i b) (R : Laws L) (hr : 1≤r) (fit : 2*r<i)
    (active : setAt L i b r) : beam L i b r := by
  have u := p.tile hr fit
  exact (p.light hr fit).mp (u.supplier R ((u.detect R).mp active)).1

theorem Top.extend (p : Top L i b) (R : Laws L) (hr : 1≤r) (fit : 2*(r+1)<i)
    (active : setAt L i b r) (more : beam L i b (r+1)) : setAt L i b (r+1) := by
  have hi := p.large
  have q := p.size
  have d := ((p.tile hr (by omega)).detect R).mp active
  apply (p.tile (by omega) fit).propagate R ((p.light (by omega) fit).mpr more)
  rwa [show site i b (r+1)-4=site i b r-2 by unfold site;omega]

theorem Top.left (p : Top L i b) (R : Laws L) (hr : 1≤r) (fit : 2*r<i)
    (on : nextAt L i b r) :
    2≤r ∧ setAt L i b (r-1) ∧ ¬setAt L i b r := by
  have j := p.tile hr fit
  have ⟨a,b',_⟩ := j.spill R on
  have u := p.large
  have c := p.low
  have z := p.size
  have right : 2≤r := by
    apply Classical.byContradiction
    intro no
    have eq : site i b r-3=i*(b-1)-1 := by unfold site;omega
    have q : (site i b r-3)/i%2=0 := by
      have eb := p.evenB
      apply q0 (b:=b-2) (by omega)
      · rw [eq,Nat.mul_sub,Nat.mul_sub,Nat.mul_one]
        rw [Nat.mul_sub,Nat.mul_one] at z
        omega
      rw [show b-2+1=b-1 by omega]
      omega
    exact switchOff R (by omega) (by omega) q a
  refine ⟨right,?_,b'⟩
  unfold setAt
  rwa [show site i b (r-1)-1=site i b r-3 by unfold site;omega]

theorem Top.retain (p : Top L i b) (R : Laws L) (hr : 1≤r) (fit : 2*r<i)
    (away : i ≤ 2*(r+b-2)) :
    endRead L i b r ↔ endRead L i (b-2) r := by
  rw [p.update R hr fit]
  refine ⟨?_,Or.inl⟩
  rintro (old|hit|side)
  · exact old
  · have h := (p.lit R hr fit hit).1
    omega
  have ⟨pos,h,_⟩ := p.left R hr fit side
  have low := p.low
  have w := (p.lit R (by omega : 1≤r-1) (by omega) h).1
  omega

theorem Top.drops (p : Top L i b) (R : Laws L) (hr : 1≤r) (fit : 2*(r+1)<i)
    (edge : dropAt (endRead L i b) r) :
    dropAt (endRead L i (b-2)) r ∨ dropAt (beam L i b) r ∨
      dropAt (beam L i b) (r-1) := by
  have off := fun q => edge.2 ((p.update R (by omega) fit).mpr q)
  rcases (p.update R hr (by omega)).mp edge.1 with u|h|e
  · exact .inl ⟨u,fun t => off (.inl t)⟩
  · exact .inr (.inl ⟨p.lit R hr (by omega) h,
      fun t => off (.inr (.inl (p.extend R hr fit h t)))⟩)
  have ⟨lo,h,stop⟩ := p.left R hr (by omega) e
  refine .inr (.inr ⟨p.lit R (by omega) (by omega) h,?_⟩)
  intro go
  have v := p.extend R (by omega : 1≤r-1) (by omega) h go
  rw [Nat.sub_add_cancel hr] at v
  exact stop v

#print axioms Top.update
#print axioms Top.lit
#print axioms Top.extend
#print axioms Top.left
#print axioms Top.retain
#print axioms Top.drops
end BCert.Advance.Fast
