import FlowBand

/-!
At the moving threshold n+r=k the gate in row 2k-1 exchanges
parity. Four odd-pair outcomes control each kind of creation on
the right of this threshold, including equality.
-/
namespace BCert.Second.Trace

variable {p : Field} {i j x n k r : Nat}

def birthD (p : Field) (i x : Nat) :=
  p.D (i-3) (x-4) ∨ p.D (i-2) (x-5) ∨
  p.D (i-3) (x-2) ∨ p.D (i-2) (x-3)

def cutD (p : Field) (i y : Nat) :=
  p.D (i-3) (y-2) ∨ p.D (i-2) (y-3) ∨
  p.D (i-2) (y-1) ∨ p.D (i-4) (y-1)

theorem no_birth (l : Laws p) (d : DLaw p) (hi : 6≤i) (hx : 2*i+4≤x)
    (odd : ((x-2)/i)%2=1) (a : ((x-4)/(i-2))%2=0) (b : ((x-2)/(i-2))%2=0)
    (clean : ¬birthD p i x) : ¬oneAt p i x := by
  have u : p.D (i-2) (x-4) := (d (by omega) (by omega)).mpr
    ⟨fun h => clean (.inl h),fun h => clean (.inr (.inl h)),l.ban (by omega) a⟩
  have v : p.D (i-2) (x-2) := (d (by omega) (by omega)).mpr
    ⟨fun h => clean (.inr (.inr (.inl h))),fun h => clean (.inr (.inr (.inr h))),l.ban (by omega) b⟩
  have g := source_of_D l d hi hx odd u v
  exact fun z => z.2.elim g.1 (fun h => g.2 h.2)

theorem no_split (l : Laws p) (d : DLaw p) (hi : 6≤i) (hj : 2*i+4≤j)
    (q : ((j-1)/(i-1))%2=1) (clean : ¬cutD p i j) : ¬p.E (i-1) j := by
  have a : Z p (i-2) (j-2) := by
    apply Classical.byContradiction
    intro no
    exact no (.inl ((d (by omega) (by omega)).mpr
      ⟨fun h => clean (.inl h),fun h => clean (.inr (.inl h)),fun h => no (.inr h)⟩))
  have b : ¬Z p (i-2) (j-1) := by
    rintro (h|h)
    · exact clean (.inr (.inr (.inl h)))
    have u := (l.h (by omega) (by omega)).mp h
    exact u.2.1 ((d (by omega) (by omega)).mpr
      ⟨fun z => clean (.inr (.inr (.inr z))),fun z => clean (.inl z),u.2.2.1⟩)
  exact (flank_stop l (by omega) (by omega) q ⟨a,b⟩).1

theorem quotientBox {w b z : Nat} (h : 0<w) (lo : w*b≤z) (up : z<w*b+w) :
    z/w=b := by
  rw [show z=w*b+(z-w*b) by omega,Nat.mul_add_div h,Nat.div_eq_of_lt (by omega),Nat.add_zero]

structure TailGates (i x : Nat) : Prop where
  base : ((x-2)/i)%2=1
  first : ((x-4)/(i-2))%2=0
  second : ((x-2)/(i-2))%2=0
  next : ((x+i-1)/(i-1))%2=1

theorem tailGates (hk : 8≤k) (hr : 1≤r) (fit : r<k) (hn : 1≤n)
    (endpt : n≤(k+2)/3) (right : k≤r+n) :
    TailGates (2*k) (atX (2*k) (2*n+1) r) := by
  let i := 2*k
  let b := 2*n+1
  let x := i*b+2*r
  have enough := Nat.mul_le_mul_right b (show 2≤i by unfold i;omega)
  have ord : 3≤b := by unfold b;omega
  have hi : 10≤i := by unfold i;omega
  have lim : 2*b<i := by unfold i b;omega
  have q : i≤2*r+b := by unfold i b;omega
  have big : 2*r<i := by unfold i;omega
  have a : (x-2)/i=b := quotientBox (by omega) (by unfold x;omega) (by unfold x;omega)
  have s : (i-2)*(b+1) = i*b - 2*b + (i-2) := by
    rw [Nat.mul_succ,Nat.sub_mul]
  have c : (x-4)/(i-2)=b+1 := quotientBox (by omega) (by unfold x;omega) (by unfold x;omega)
  have e : (x-2)/(i-2)=b+1 := quotientBox (by omega) (by unfold x;omega) (by unfold x;omega)
  have u : (i-1)*(b+2) = i*b - b + (i-1)+(i-1) := by
    rw [Nat.mul_succ,Nat.mul_succ,Nat.sub_mul,Nat.one_mul]
  have y : (x+i-1)/(i-1)=b+2 := quotientBox (by omega) (by unfold x;omega) (by unfold x;omega)
  have parity : b%2=1 := by unfold b;omega
  change TailGates i x
  exact ⟨by rw [a];omega,by rw [c];omega,by rw [e];omega,by rw [y];omega⟩

#print axioms no_birth
#print axioms no_split
#print axioms tailGates
end BCert.Second.Trace
