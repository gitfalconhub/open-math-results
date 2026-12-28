import ParityCost

/-!
The cost of a whole uninterrupted strip of columns, sampled every
second column. An even lag cancels all interior current-row edges.
-/
namespace BCert.Second
open BCert.Window
open Classical
noncomputable section

def chi (p : Field) (i j : Nat) :=
  phase (p.E i j) (closed p i j) (signal p i j)

def jump (v : Word) (j : Nat) := diff (v j) (v (j+2))

def lag (p : Field) (i j : Nat) := p.E i (j-i)

def mergeLoss (p : Field) (i j : Nat) :=
  jump (lag p i) j + jump (p.E (i-1)) j - jump (closed p i) j

def excess (p : Field) (i j : Nat) :=
  if jump (closed p i) j + jump (signal p i) j + chi p i (j+2) =
    jump (p.E i) j + chi p i j then 0 else 1

def rebate (p : Field) (i j : Nat) := mergeLoss p i j + 2*excess p i j

def bill (p : Field) (i j : Nat) :=
  jump (p.E (i-1)) j + jump (signal p i) j

variable {p : Field} {i j b k : Nat}

theorem oneStep (l : Laws p) (d : DLaw p) (hi : 4≤i) (hj : 2*i≤j) :
    jump (p.E i) j + rebate p i j + chi p i j =
      jump (lag p i) j + bill p i j + chi p i (j+2) := by
  have a : jump (closed p i) j ≤ jump (lag p i) j + jump (p.E (i-1)) j :=
    union_le _ _ _ _
  have h : jump (closed p i) j + jump (signal p i) j + chi p i (j+2) =
          jump (p.E i) j + chi p i j ∨
      jump (closed p i) j + jump (signal p i) j + chi p i (j+2) =
          jump (p.E i) j + chi p i j + 2 :=
    binary (direction l d hi hj)
  unfold rebate mergeLoss excess bill
  split <;> omega

def strides (v : Word) (b n : Nat) := total (fun r => jump v (b+2*r)) 0 n

def cost (p : Field) (i b n : Nat) := total (fun r => bill p i (b+2*r)) 0 n
def saved (p : Field) (i b n : Nat) := total (fun r => rebate p i (b+2*r)) 0 n

theorem strip (l : Laws p) (d : DLaw p) (hi : 4≤i) (hb : 2*i≤b) (n : Nat) :
    strides (p.E i) b n + saved p i b n + chi p i b =
      strides (p.E i) (b-i) n + cost p i b n + chi p i (b+2*n) := by
  induction n with
  | zero => simp [strides,saved,cost,total]
  | succ n ih =>
    have h := oneStep l d hi (by omega : 2*i≤b+2*n)
    have e : jump (lag p i) (b+2*n) = jump (p.E i) (b-i+2*n) := by
      unfold jump lag
      rw [show b+2*n-i=b-i+2*n by omega, show b+2*n+2-i=b-i+2*n+2 by omega]
    rw [e] at h
    unfold strides saved cost at *
    rw [total,total,total,total,Nat.zero_add,show b+2*(n+1)=b+2*n+2 by omega]
    omega

theorem strides_add (v : Word) (b r n : Nat) :
    strides v b (r+n) = strides v b r + strides v (b+2*r) n := by
  induction n with
  | zero => simp [strides,total]
  | succ n ih =>
    rw [← Nat.add_assoc]
    unfold strides at *
    rw [total,ih,total,Nat.zero_add,Nat.zero_add,
      show b+2*(r+n)=b+2*r+2*n by omega,Nat.add_assoc]

/-- At an even lag, only two windows of width k survive.
The strip length n has no divisibility or lower-bound requirement. -/
theorem cancel (l : Laws p) (d : DLaw p) (hk : 2≤k) (hb : 4*k≤b) (n : Nat) :
    strides (p.E (2*k)) (b-2*k+2*n) k +
        saved p (2*k) b n + chi p (2*k) b =
      strides (p.E (2*k)) (b-2*k) k +
        cost p (2*k) b n + chi p (2*k) (b+2*n) := by
  have cut := strip l d (by omega : 4≤2*k) (by omega : 2*(2*k)≤b) n
  have beg := strides_add (p.E (2*k)) (b-2*k) k n
  have last := strides_add (p.E (2*k)) (b-2*k) n k
  rw [Nat.sub_add_cancel (by omega : 2*k≤b),Nat.add_comm k n] at beg
  omega

theorem stripBound (l : Laws p) (d : DLaw p) (hk : 2≤k) (hb : 4*k≤b) (n : Nat) :
    strides (p.E (2*k)) (b-2*k+2*n) k + saved p (2*k) b n ≤
      strides (p.E (2*k)) (b-2*k) k + cost p (2*k) b n + 1 := by
  have h := cancel l d hk hb n
  have t : chi p (2*k) (b+2*n) ≤ 1 := phase_le _ _ _
  omega

#print axioms oneStep
#print axioms strip
#print axioms cancel
#print axioms stripBound
end
end BCert.Second
