import StitchThree
namespace BCert.Stitch
open Second Window

def start (i a t : Nat) := i*(2*t) + 2*a
def first (i a t : Nat) := start i a t + i
def raw (p : Field) (i a t : Nat) (j : Nat) := p.E i (first i a t + j)
def readout (p : Field) (i t : Nat) (a : Nat) := p.E i (start i a t)

variable {p : Field} {i a n t j : Nat}

theorem grid (hi : 4≤i) (ha : 1≤a) (hn : 2*(a+n)<i) (t : Nat) :
    Band i (start i a (t+1)) (2*n) := by
  let x := 2*(t+1)
  have val : 2*i ≤ i*x := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left i (by unfold x;omega)
  have pos : 0<i := by omega
  have opp (d : Nat) (hd : d<i) : ((i*(x+1)+d)/i)%2=1 := by
    rw [Nat.mul_add_div pos,Nat.div_eq_of_lt hd]
    unfold x
    omega
  change Band i (i*x+2*a) (2*n)
  refine ⟨hi,by omega,?_,?_,?_⟩
  · rw [show i*x+2*a+i-1=i*(x+1)+(2*a-1) by rw [Nat.mul_succ];omega]
    apply opp
    omega
  · intro z hz
    rw [show i*x+2*a+z-1=i*x+(2*a+z-1) by omega,Nat.mul_add_div pos,
        Nat.div_eq_of_lt (by omega : 2*a+z-1<i)]
    unfold x
    omega
  · intro z hz
    rw [show i*x+2*a+z+i=i*(x+1)+(2*a+z) by rw [Nat.mul_succ];omega]
    apply opp
    omega

theorem back (i a t j : Nat) :
    start i a (t+1)+j-i = first i a t+j := by
  unfold first start
  rw [Nat.mul_succ 2 t, Nat.mul_add i, Nat.mul_two i]
  omega

theorem localZone (hi : 4≤i) (ha : 1≤a) (hn : 2*(a+1)<i) (t : Nat) :
    Zone i (start i a (t+1)) := by
  have g := grid hi ha hn t
  refine ⟨by omega,g.start,g.shut 0 (by decide),?_,?_,g.previous,?_⟩
  · exact g.shut 1 (by decide)
  · exact g.shut 2 (by decide)
  · have h := g.live 1 (by decide)
    rwa [show start i a (t+1)+1+i=start i a (t+1)+i+1 by omega] at h

/-- On a persistent left site the right site is reset to zero, reset
    to one or copied. All three tests use only the previous row. -/
theorem localTransfer (l : Laws p) (hi : 4≤i) (ha : 1≤a) (hn : 2*(a+1)<i)
    (old : raw p i a t 0) (lit : raw p i a (t+1) 0) :
    raw p i a (t+1) 2 ↔ pass p i (start i a (t+1)) ∧
      (¬hold p i (start i a (t+1)) ∨ raw p i a t 2) := by
  have eq : start i a (t+1)-i=first i a t := back i a t 0
  have h := transfer l (localZone hi ha hn t) lit (by rw [eq];exact old)
  rw [eq] at h
  exact h

#print axioms grid
#print axioms localTransfer
end BCert.Stitch
