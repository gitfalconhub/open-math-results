import DiagonalGuard

/-!
Certificates for positive answers. A guard can be supplied just after
an odd pulse, transmitted vertically, transmitted diagonally, or
forced entirely by the next earlier row.
-/
namespace BCert.Second.Trace

variable {p : Field} {i r t T m x : Nat}

def freeBirth (p : Field) (m x : Nat) :=
  clear p m x ∧ reset p m (x-m)

theorem born (l : Laws p) (d : DLaw p) (hm : 4≤m) (hx : 2*m+3≤x)
    (b : freeBirth p m x) : p.E m x :=
  (free l d hm (by omega) b.1).mpr (stop l (by omega) (by omega) b.2)

def calm (p : Field) (i t r : Nat) :=
  ¬shock p (i-1) (atX i t r-1)

theorem down (l : Laws p) (hi : 6≤i) (hr : 1≤r) (ht : 3≤t)
    (prev : lit p i (t-1) r) (ok : calm p i t r) :
    lit p i t r := by
  have big := high (i:=i) (t:=t-1) (by omega) hr
  apply next_clean l (m:=i-1) (y:=atX i (t-1) r-1) (by omega) (by omega) _ prev ok
  have eq := time_eq (t:=t) (by omega) i r
  omega

theorem byClear (l : Laws p) (d : DLaw p) (hi : 6≤i) (hr : 1≤r) (ht : 4≤t)
    (prev : lit p i (t-2) r) (middle : calm p i (t-1) r)
    (clearEnd : clear p (i-1) (atX i t r-1)) : lit p i t r := by
  have mid := down (t:=t-1) l hi hr (by omega) prev middle
  have big := high (i:=i) (t:=t-1) (by omega) hr
  have endpt := high (i:=i) (t:=t) (by omega) hr
  have ex := held l (m:=i-1) (y:=atX i (t-1) r-1) (x:=atX i t r-1)
    (by omega) (by omega) (by have eq := time_eq (t:=t) (by omega) i r;omega) mid
  exact (free l d (by omega) (by omega) clearEnd).mpr ex.2

/-- The two indices are the physical sample time and the site. -/
inductive Grows (p : Field) (i : Nat) : Nat → Nat → Prop where
  | fresh {t r : Nat} : spike p i (t-1) r → lit p i t r → Grows p i t r
  | above {t r : Nat} : 4≤t → 1≤r → Grows p i (t-2) r →
      calm p i (t-1) r → calm p i t r → Grows p i t r
  | slant {t r : Nat} : 4≤t → 2≤r → Grows p i t (r-1) → Grows p i (t-2) (r+1) →
      calm p i t r → Grows p i t r
  | launch {t r : Nat} : 4≤t → 1≤r → freeBirth p (i-1) (atX i t r-1) → Grows p i t r
  | restart {t r : Nat} : 4≤t → 1≤r → Grows p i (t-2) r →
      calm p i (t-1) r → clear p (i-1) (atX i t r-1) → Grows p i t r

theorem grows_lit (l : Laws p) (d : DLaw p) (hi : 6≤i) (u : Grows p i t r) :
    lit p i t r := by
  induction u with
  | fresh _ g => exact g
  | @above t r ht hr _ a b ih =>
    exact down l hi hr (by omega) (down (t:=t-1) l hi hr (by omega) ih a) b
  | slant ht hr _ _ a left up =>
    exact (diagonal l (by omega) (by omega) (by omega) left up).mpr a
  | @launch t r ht hr a =>
    have big := high (i:=i) (t:=t) (by omega) hr
    exact born l d (by omega) (by omega) a
  | restart ht hr _ mid fin ih =>
    exact byClear l d hi hr ht ih mid fin

/-- Any pulse followed at the even times by these certificates gives
a positive answer. Once the pulse is supplied, no entry of row i is read. -/
def confirmed (p : Field) (i T r : Nat) :=
  ∃ t, 2≤t ∧ t<T ∧ t%2=1 ∧ spike p i t r ∧
    ∀ s, t<s → s≤T → s%2=0 → Grows p i s r

theorem confirmed_last (l : Laws p) (d : DLaw p) (hi : 6≤i)
    (u : confirmed p i T r) : LastOdd p i T r := by
  obtain ⟨t,ht,le,odd,z,h⟩ := u
  exact ⟨t,ht,le,odd,z.1,z.2,fun s a b c => grows_lit l d hi (h s a b c)⟩

theorem confirmed_yes (l : Laws p) (d : DLaw p) (hi : 6≤i) (hr : 1≤r)
    (fit : 2*r<i) (ev : T%2=0) (u : confirmed p i T r) :
    band p i T r :=
  lastOdd_yes l hi hr fit ev (confirmed_last l d hi u)

#print axioms born
#print axioms byClear
#print axioms grows_lit
#print axioms confirmed_last
#print axioms confirmed_yes
end BCert.Second.Trace
