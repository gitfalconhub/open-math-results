import NearDeep

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}


/-- A successful earlier reading prevents this adjacent diagonal
event, even when the one-site extension is present. -/
theorem Tile.noDiagonal (p : Tile L i x) (R : Laws L) (off : ¬E L i x) :
    ¬D L i (x-1) := by
  have big := p.large
  have high := p.high
  intro d
  have n := (R.right (by omega : 2≤i) (by omega : 2*i<x-1)).mp d
  have no : ¬D L (i-1) (x-2) := fun v => n.2.2 ((p.detect R).mpr v)
  have mix : H L (i-1) (x-1) := by
    apply Classical.byContradiction
    intro bad
    apply n.1
    apply (R.right (by omega) (by omega)).mpr
    rw [show i-1-1=i-2 by omega,show x-1-1=x-2 by omega]
    exact ⟨p.odd.2,no,bad⟩
  have old : ¬E L i (x-i) := by
    intro g
    have a := ((R.left (by omega : 2≤i) (by omega : 2*i<x-i)).mp g).1
    exact ((R.middle (by omega : 2≤i-1) (by omega : 2*(i-1)<x-1)).mp mix).2.2.2.2
      ((p.middle R).mpr a)
  rcases (p.step R).mp off with v|v|v
  · exact old v
  · exact n.2.2 v
  have h := (p.spill R v).1
  apply n.2.1
  rw [show x-1-1=x-2 by omega]
  apply (R.right (by omega) (by omega)).mpr
  rw [show x-2-1=x-3 by omega]
  have b := (R.middle (by omega : 2≤i) (by omega : 2*i<x-2))
  exact ⟨no,fun k => ((R.right (by omega : 2≤i) (by omega : 2*i<x-3)).mp k).2.2 h,
    fun k => (b.mp k).2.2.2.1 h⟩

namespace Near

theorem dark (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s≤p)
    (on : shade L i p (s-2)) : ¬D L (i-6) (lowAt i p s-1) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  have z := Q.below R (by omega) (by omega) on
  rw [show lowAt i p (s-2)+4=lowAt i p s by unfold lowAt;omega] at z
  have q := Q.middleGrid.earlier.toTop
  rw [show i-5-1=i-6 by omega] at q
  have b := q.tile (by omega : 1≤s-4) (by omega)
  have e : site (i-6) p (s-4)=lowAt i p s := by
    unfold site lowAt
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul];omega
  rw [e] at b
  apply b.noDiagonal R
  intro a
  have h0 : 2*(i-5) < lowAt i p s := by unfold lowAt;omega
  have v := ((R.left (by omega) h0).mp z).1
  rw [show i-5-1=i-6 by omega] at v
  exact v a

theorem oddTrace (Q : Near L i p) (R : Laws L) (lo : 5≤s) (hi : 2*s≤p)
    (on : shade L i p (s-2)) :
    D L (i-5) (lowAt i p s-1) ↔ ¬traceBit L i p (s-1) := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  have h0 : 2*(i-5) < lowAt i p s-1 := by unfold lowAt;omega
  have shut : (lowAt i p s-1)/(i-5)%2=0 := by
    unfold lowAt
    apply q0 (b:=p-2) (by omega) <;>
      simp only [Nat.mul_succ,Nat.mul_sub,Nat.sub_mul] <;> omega
  rw [R.right (by omega) h0,show i-5-1=i-6 by omega,
      show lowAt i p s-1-1=lowAt i p (s-1) by unfold lowAt;omega]
  exact ⟨fun v => v.2.1,fun v => ⟨Q.dark R lo hi on,v,switchOff R (by omega) h0 shut⟩⟩

theorem descend (Q : Near L i p) (R : Laws L) (lo : 4≤j) (le : j≤s) (hi : 2*s≤p)
    (on : shade L i p (s-2)) (one : traceBit L i p s) : traceBit L i p j := by
  have loc := Q.idx
  obtain ⟨h,ep,bg,sz,ev⟩ := Q.size
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases eq : j=s
    · rwa [eq]
    apply ih (s-1) (by omega) (by omega) (by omega) (Q.earlierShade R (by omega) (by omega) on)
    have h0 : 2*(i-5) < lowAt i p s := by unfold lowAt;omega
    exact Classical.byContradiction fun no => ((R.right (by omega) h0).mp one).2.1
      ((Q.oddTrace R (by omega) hi on).mpr no)

#print axioms Tile.noDiagonal
#print axioms dark
#print axioms oddTrace
#print axioms descend
end Near
end BCert.Advance.Fast
