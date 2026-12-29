import RiseCut
import GapCompare

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! If the preceding row is in phase, the count at a cut is exactly
the variation of the ordinary samples. No phase hypothesis on the
sampled row is needed. -/
variable {p : Field} {r a : Nat}

/-- Start at an even physical column a, so the short count starts at a+1. -/
def phase (p : Field) (r a : Nat) :=
  ∀ z, a<z → (p.E (r-1) z ↔ z%2=1)

theorem front_at (h : phase p r a) (hr : 3≤r) (ev : r%2=0)
    {z : Nat} (hz : a<z) : front p r z ↔ z%2=1 := by
  rw [front,h _ (by omega)]
  omega

theorem pair (h : phase p r a) (hr : 3≤r) (ev : r%2=0)
    (ha : a%2=0) (j : Nat) :
    delta (GapCut.sample (p.E r) a) j =
      bit (short p r (a+2*j+2)) + bit (long p r (a+2*j+3)) := by
  rw [delta,GapCut.sample,GapCut.sample,show a+2*(j+1)=a+2*j+2 by omega]
  have x : ¬front p r (a+2*j+2) :=
    fun k => (by omega : ¬(a+2*j+2)%2=1) ((front_at h hr ev (by omega)).mp k)
  have y : front p r (a+2*j+3) := (front_at h hr ev (by omega)).mpr (by omega)
  rw [short,long,rise,fall,show a+2*j+3-1=a+2*j+2 by omega,Nat.add_sub_cancel]
  by_cases u : p.E r (a+2*j) <;> by_cases v : p.E r (a+2*j+2) <;>
    simp [bit,x,y,u,v]

theorem equals (h : phase p r a) (hr : 3≤r) (ev : r%2=0)
    (ha : a%2=0) (j : Nat) :
    changes (GapCut.sample (p.E r) a) 0 (j+1) =
      total (fun t => bit (short p r t)) (a+1) (2*(j+1)+1) +
      total (fun t => bit (long p r t)) (a+3) (2*(j+1)-1) := by
  have s : ∀ u, bit (short p r (a+2*u+1))=0 := by
    intro u
    have on : front p r (a+2*u+1) := (front_at h hr ev (by omega)).mpr (by omega)
    simp [short,bit,on]
  have l : ∀ u, bit (long p r (a+2*u+4))=0 := by
    intro u
    have off : ¬front p r (a+2*u+4) :=
      fun k => (by omega : ¬(a+2*u+4)%2=1) ((front_at h hr ev (by omega)).mp k)
    simp [long,bit,off]
  unfold changes
  induction j with
  | zero =>
    have x := s 0
    have y := s 1
    have z := pair h hr ev ha 0
    simpa [total,show bit (short p r (a+1))=0 from x,
      show bit (short p r (a+3))=0 from y] using z
  | succ j ih =>
    rw [total,Nat.zero_add,pair h hr ev ha,ih,
      show 2*(j+1+1)+1=2*(j+1)+1+1+1 by omega,
      show 2*(j+1+1)-1=2*(j+1)-1+1+1 by omega,
      total.eq_2 _ _ (2*(j+1)+1+1),total.eq_2 _ _ (2*(j+1)+1),
      total.eq_2 _ _ (2*(j+1)-1+1),total.eq_2 _ _ (2*(j+1)-1)]
    rw [show a+1+(2*(j+1)+1+1)=a+2*(j+2)+1 by omega,s,
      show a+1+(2*(j+1)+1)=a+2*(j+1)+2 by omega,
      show a+3+(2*(j+1)-1+1)=a+2*(j+1)+3 by omega,
      show a+3+(2*(j+1)-1)=a+2*j+4 by omega,l]
    omega

theorem complete (h : phase p r a) (hr : 3≤r) (ha : a%2=0)
    {k : Nat} (eq : r=2*k) :
    changes (GapCut.sample (p.E r) a) 0 k = mass p r (a+1) := by
  have ev : r%2=0 := by omega
  have z : ∀ u, a<u → bit (carry p r u)=0 := by
    intro u le
    simp [carry,bit,front_at h hr ev le,h u le]
    omega
  obtain _|k := k
  · omega
  rw [equals h hr ev ha,mass,←eq,show a+1+2=a+3 by omega]
  have u : total (fun t => bit (carry p r t)) (a+1+r-1) 2=0 := by
    simp only [total,z _ (show a<a+1+r-1 by omega),
      z _ (show a<a+1+r-1+1 by omega),Nat.add_zero]
  rw [u]; omega

#print axioms pair
#print axioms complete
end
end BCert.RiseTransfer
