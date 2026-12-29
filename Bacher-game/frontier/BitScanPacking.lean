import BitScanPhase

/-! Scan left to right. A forced equality consumes one edge no matter
    where it occurs between two inconsistent phase labels. -/
namespace BCert.BitScan
open Classical
variable {f : ℕ → Tag} {a b n r : ℕ}

def quiet (f : ℕ → Tag) (a b : ℕ) : Prop :=
  ∀ x y, a≤x → x<y → y≤b → ¬clash f x y

/-- Endpoints here are both inclusive. Cut just before the first
    inconsistent endpoint and restart at that endpoint. -/
inductive Scan (f : ℕ → Tag) : ℕ → ℕ → ℕ → Prop
  | done {a b : ℕ} : a≤b → quiet f a b → Scan f a b 0
  | cut {a b x y r : ℕ} : a≤x → x<y → y≤b → quiet f a (y-1) →
      clash f x y → Scan f y b r → Scan f a b (r+1)

theorem scanExists (f : ℕ → Tag) (a b : ℕ) (le : a≤b) : ∃ r, Scan f a b r := by
  by_cases h : ∃ y, y≤b ∧ ∃ x, a≤x ∧ x<y ∧ clash f x y
  · let y := Nat.find h
    obtain ⟨hi,x,lo,lt,p⟩ := Nat.find_spec h
    change y≤b at hi
    change x<y at lt
    change clash f x y at p
    have early : quiet f a (y-1) := by
      intro u v hu huv hv c
      have t : v<y := by omega
      exact Nat.find_min h t ⟨by omega,u,hu,huv,c⟩
    obtain ⟨r,tail⟩ := scanExists f y b hi
    exact ⟨r+1,.cut lo lt hi early p tail⟩
  exact ⟨0,.done le (fun x y lo lt hi c => h ⟨y,hi,x,lo,lt,c⟩)⟩
termination_by b-a
decreasing_by omega

theorem Scan.pack (h : Scan f a b r) : Saved f a (b-a) r := by
  induction h with
  | done _ _ => exact .free _ _
  | @cut a b x y r lo lt hi _ p _ tail =>
    have hit : Saved f x (y-x) 1 := .hit (by rwa [show x+(y-x)=y by omega])
    have start : Saved f a (y-a) 1 := by
      have next : Saved f (a+(x-a)) (y-x) 1 := by rw [show a+(x-a)=x by omega];exact hit
      have u := Saved.join (.free a (x-a)) next
      rwa [show x-a+(y-x)=y-a by omega] at u
    have rest : Saved f (a+(y-a)) (b-y) r := by rw [show a+(y-a)=y by omega];exact tail
    have u := Saved.join start rest
    rwa [show y-a+(b-y)=b-a by omega,Nat.add_comm 1 r] at u

def prices (f : ℕ → Tag) (a b : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ x y, a≤x → x≤y → y≤b → clash f x y → p x < p y

theorem noLoop (f : ℕ → Tag) (x : ℕ) : ¬clash f x x := fun z => z.2 rfl

theorem Scan.dual (h : Scan f a b r) :
    ∃ p : ℕ → ℕ, Monotone p ∧ p a=0 ∧ p b=r ∧ prices f a b p := by
  induction h with
  | done _ q =>
    refine ⟨fun _ => 0,fun _ _ _ => le_rfl,rfl,rfl,?_⟩
    intro x y hx le hy d
    rcases le.eq_or_lt with e|lt
    · subst y;exact (noLoop _ _ d).elim
    exact (q _ _ hx lt hy d).elim
  | @cut a b x y r lo lt hi q _ _ ih =>
    obtain ⟨p,mono,_,last,inc⟩ := ih
    let t := fun u => if u<y then 0 else p u+1
    refine ⟨t,?_,?_,?_,?_⟩
    · intro u v h
      have := mono h
      unfold t
      split_ifs <;> omega
    · exact if_pos (by omega)
    · unfold t
      rw [if_neg (by omega : ¬b<y),last]
    intro u v hu uv hv d
    have far : y≤v := by
      by_contra no
      rcases uv.eq_or_lt with e|l
      · subst v;exact noLoop _ _ d
      exact q _ _ hu l (by omega) d
    unfold t
    rw [if_neg (by omega : ¬v<y)]
    split
    · omega
    have z := inc u v (by omega) uv hv d
    omega

theorem Saved.bound {p : ℕ → ℕ} (m : Monotone p)
    (h : Saved f a n r) (z : prices f a (a+n) p) : p a+r≤p (a+n) := by
  induction h with
  | free a n => exact m (by omega)
  | @hit a n d => exact z a (a+n) le_rfl (by omega) le_rfl d
  | @join a n k c d _ _ left right =>
    have u := left (fun x y lo l hi h => z x y lo l (by omega) h)
    have v := right (fun x y lo l hi h => z x y (by omega) l (by omega) h)
    rw [Nat.add_assoc a n k] at v
    omega

theorem optimal {s : ℕ} (h : Scan f a (a+n) r) (other : Saved f a n s) : s≤r := by
  obtain ⟨p,m,lo,hi,z⟩ := h.dual
  have q := other.bound m z
  omega

#print axioms scanExists
#print axioms Scan.pack
#print axioms Scan.dual
#print axioms Saved.bound
#print axioms optimal
end BCert.BitScan
