import EarlierBit

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i b r : Nat}

/-- The three bits 0,0,1 ending at site r. -/
def opening (v : Word) (r : Nat) := ¬v (r-2) ∧ ¬v (r-1) ∧ v r

theorem Back.start (p : Back L i b) (R : Laws L)
    (lo : i+11 ≤ 2*r+3*b) (fit : 2*r<i)
    (on : setAt L i b r) (off : ¬setAt L i b (r-1)) : opening (beam L i b) r := by
  have up := p.upper
  have hb := p.low
  have g := p.toTop.lit R (by omega) fit on
  have pos := g.1
  have P := p.toTop.fresh R (by omega) fit on off
  have w := p.double R (by omega) (by omega) P
  exact ⟨w.1,w.2,g⟩

theorem Back.noSpill (p : Back L i b) (R : Laws L)
    (lo : i+9 ≤ 2*r+3*b) (fit : 2*r<i) : ¬nextAt L i b r := by
  have up := p.upper
  have hb := p.low
  have ev := p.even
  intro on
  have ⟨_,hit,_⟩ := p.toTop.left R (by omega) fit on
  have g := p.toTop.lit R (by omega) (by omega) hit
  have pos := g.1
  have v : driver L i b r := by
    unfold driver;rw [←p.toTop.old_eq]
    exact ((p.toTop.tile (by omega) fit).spill R on).2.2
  exact (p.double R lo (by omega) v).1 g

theorem Back.last (p : Back L i b) (R : Laws L)
    (fit : 2*r<i) (away : i ≤ 2*(r+b-1)) :
    endRead L i b r ↔ endRead L i (b-2) r := by
  have up := p.upper
  have hb := p.low
  have low := p.lower
  have large := p.large
  rw [p.toTop.update R (by omega) fit, or_iff_left (p.noSpill R (by omega) fit)]
  exact or_iff_left (fun a => by have := (p.toTop.lit R (by omega) fit a).1;omega)

theorem Back.rise (p : Back L i b) (R : Laws L)
    (hr : 1≤r) (lo : i+9≤2*r+3*b) (fit : 2*(r+1)<i)
    (off : ¬endRead L i b r) (on : endRead L i b (r+1)) :
    (¬endRead L i (b-2) r ∧ endRead L i (b-2) (r+1)) ∨
      opening (beam L i b) (r+1) := by
  have h := fun a => off ((p.toTop.update R hr (by omega)).mpr a)
  rcases (p.toTop.update R (by omega) fit).mp on with old|hit|j
  · exact .inl ⟨fun w => h (.inl w),old⟩
  · exact .inr (p.start R (by omega) fit hit (fun w => h (.inr (.inl w))))
  exact False.elim (p.noSpill R (by omega) fit j)

#print axioms Back.start
#print axioms Back.noSpill
#print axioms Back.last
#print axioms Back.rise
end BCert.Advance.Fast
