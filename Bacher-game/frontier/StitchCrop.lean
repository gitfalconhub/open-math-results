import StitchRestart
namespace BCert.Stitch
open Second Window
variable {p : Field} {i a n t m b : Nat} {f : Word}

theorem shorterWidth (h : Reach p i a n t m f) (le : b≤n) :
    Reach p i a b t m f := by
  induction m generalizing f with
  | zero => exact fun j lt => (show free n f from h) j (by omega)
  | succ m ih =>
    obtain ⟨u,x,y,r,mo,eq⟩ := h
    exact ⟨u,x,y,ih r,mo,fun j hj => eq _ (by omega)⟩

theorem prefixRead (h : Reading p i a n t m f) (le : b≤n) :
    Reading p i a b t m f := by
  obtain ⟨u,x,y,r,mo,eq⟩ := h
  exact ⟨u,x,y,shorterWidth r le,mo,fun j hj => eq _ (by omega)⟩

theorem advance (d : DLaws p) (hi : 4≤i) (ha : 1≤a)
    (t : Nat) (u : Word) (a' b' : Prop) :
    let v := start i a (t+1)
    let w := start i (a+1) (t+1)
    ∃ x y, mode p i w x y ∧ ∀ j,
      scan p i v u a' b' (j+2) = scan p i w (shift u) x y j := by
  have pre : 2*i ≤ i*(2*(t+1)) := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left i (by omega)
  have h := crop d hi (by unfold start;omega : 2*i+2≤start i a (t+1)) u a' b'
  rw [show start i a (t+1)+2=start i (a+1) (t+1) by unfold start;omega] at h
  exact h

theorem successor (d : DLaws p) (hi : 4≤i) (ha : 1≤a)
    (h : Reach p i a (n+1) t m f) : Reach p i (a+1) n t m (shift f) := by
  induction m generalizing f with
  | zero =>
    intro j lt
    have q := (show free (n+1) f from h) (j+2) (by omega)
    exact q
  | succ m ih =>
    obtain ⟨u,x,y,r,_,eq⟩ := h
    obtain ⟨x',y',mo,s⟩ := advance d hi ha (t+m) u x y
    refine ⟨_,x',y',ih r,mo,fun j le => ?_⟩
    rw [←s]
    exact eq (j+2) (by omega)

theorem shiftRead (d : DLaws p) (hi : 4≤i) (ha : 1≤a)
    (h : Reading p i a (n+1) t m f) : Reading p i (a+1) n t m f := by
  obtain ⟨u,x,y,r,_,eq⟩ := h
  obtain ⟨x',y',mo,s⟩ := advance d hi ha (t+m) u x y
  refine ⟨_,x',y',successor d hi ha r,mo,fun j le => ?_⟩
  rw [←s,show a+1+j=a+(j+1) by omega,show 2*j+2=2*(j+1) by omega]
  exact eq (j+1) (by omega)

theorem suffixRead (d : DLaws p) (hi : 4≤i) (ha : 1≤a)
    (h : Reading p i a (b+n) t m f) : Reading p i (a+b) n t m f := by
  induction b generalizing a with
  | zero => simpa using h
  | succ b ih =>
    rw [show b.succ+n=b+n+1 by omega] at h
    rw [show a+b.succ=a+1+b by omega]
    exact ih (by omega) (shiftRead d hi ha h)

#print axioms shorterWidth
#print axioms prefixRead
#print axioms successor
#print axioms shiftRead
#print axioms suffixRead
end BCert.Stitch
