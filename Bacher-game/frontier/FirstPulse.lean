import OpeningCost

/-!
When k is a multiple of three, the additional mixed entries can
fill at most the first run of the translated word. No other fill
or later restart is possible.
-/
namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i b r s u : Nat}

structure Third (L : Field) (i b : Nat) : Prop extends Back L i b where
  exactSize : 3*b=i+6
  firstPhase : ∀ j ≥ i*(b-3)+1, Regular L (i-2) j

theorem Third.leftDriver (p : Third L i b) (R : Laws L)
    (lo : 2≤r) (fit : 2*(r+b-1)≤i) (one : driver L i b r) :
    driver L i b (r-1) := by
  have h := p.large
  have z := p.exactSize
  have j := p.low
  have g := p.toTop.size
  have ev := p.even
  rw [Nat.mul_sub,Nat.mul_one] at g
  have y : priorSite i b r=i*b-i*2+2*r := by unfold priorSite;rw [Nat.mul_sub]
  have e : priorSite i b r%2=0 := by
    have : (i*(b-2))%2=0 := by rw [Nat.mul_mod,ev];simp
    unfold priorSite;omega
  have high : i*(b-3)+1 ≤ priorSite i b r-1 := by rw [Nat.mul_sub];omega
  have clear := (evenOff (p.firstPhase _ high) (by omega) (by omega)).1
  have prev := ((R.left (by omega : 2≤i-1) (by omega : 2*(i-1)<priorSite i b r)).mp one).2.1
  have eb := p.evenB
  have closed : (priorSite i b r-2)/(i-1)%2=0 := by
    apply q0 (b:=b-2) (by omega) <;>
      simp only [Nat.mul_succ,Nat.sub_mul,Nat.mul_sub] <;> omega
  unfold driver
  rw [show priorSite i b (r-1)=priorSite i b r-2 by unfold priorSite;omega]
  apply Classical.byContradiction
  intro no
  apply prev
  apply (R.left (by omega) (by omega)).mpr
  refine ⟨clear,no,?_,switchOff R (by omega) (by omega) closed⟩
  rw [show priorSite i b r-1-(i-1)=priorSite i b r-i by omega,p.toTop.site_lag]
  exact p.toBack.earlier R (by omega) fit

theorem Third.prefix (p : Third L i b) (R : Laws L)
    (pos : 1≤s) (le : s≤r) (fit : 2*(r+b-1)≤i) (one : driver L i b r) :
    driver L i b s := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases eq : s=r
    · rwa [eq]
    exact ih (r-1) (by omega) (by omega) (by omega)
      (p.leftDriver R (by omega) fit one)

theorem Third.clean (p : Third L i b) (R : Laws L)
    (hr : 1≤r) (fit : 2*r<i) :
    endRead L i b r ↔ endRead L i (b-2) r ∨ setAt L i b r := by
  rw [p.toTop.update R hr fit]
  have off : ¬nextAt L i b r := by
    intro on
    have u := (p.toTop.left R hr fit on).1
    have w := p.exactSize
    exact p.toBack.noSpill R (by omega) fit on
  rw [or_iff_left off]

theorem Third.lock (p : Third L i b) (R : Laws L)
    (hs : 1≤s) (lt : s<r) (fit : 2*r<i)
    (old : beam L i b s) (on : setAt L i b r) : setAt L i b (r-1) := by
  apply Classical.byContradiction
  intro no
  have press := p.toTop.fresh R (by omega) fit on no
  have a := (p.toTop.lit R (by omega) fit on).1
  have e := p.even
  have h := p.low
  exact p.toTop.exclude R hs (by omega) old (p.prefix R hs (by omega) (by omega) press)

theorem Third.rewind (p : Third L i b) (R : Laws L)
    (hs : 1≤s) (lo : s≤u) (le : u≤r) (fit : 2*r<i)
    (old : beam L i b s) (on : setAt L i b r) : setAt L i b u := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases eq : u=r
    · rwa [eq]
    exact ih (r-1) (by omega) (by omega) (by omega)
      (p.lock R hs (by omega) fit old on)

theorem Third.entry (p : Third L i b) (R : Laws L)
    (hs : 1≤s) (lt : s<u) (le : u≤r) (fit : 2*r<i)
    (old : beam L i b s) (zero : ¬beam L i b u) :
    endRead L i b r ↔ endRead L i (b-2) r := by
  rw [p.clean R (by omega) fit]
  exact or_iff_left (fun on => zero (p.toTop.lit R (by omega) (by omega)
    (p.rewind R hs (by omega) le fit old on)))

#print axioms Third.leftDriver
#print axioms Third.prefix
#print axioms Third.clean
#print axioms Third.lock
#print axioms Third.rewind
#print axioms Third.entry
end BCert.Advance.Fast
