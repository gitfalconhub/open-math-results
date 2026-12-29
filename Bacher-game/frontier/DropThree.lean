import DropPhysical
import SecondCourse

/-!
The prescribed final alternation requires three distinct sites in
the preceding row. Each gives an actual losing position with an
even paired column. The last site must have a key at time ≥2.
-/
namespace BCert.Row12.Falling
open Travel BCert.Row12.Warm Early Progression BCert.Second
open BCert.Second.Gap (unit)
open scoped Classical
variable {L : Set Pos} {k j a n r s t u v x y : ℕ}

open Ends LeftCertificate

theorem band_key (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t) (le : t ≤ u)
    (ha : 1 ≤ a) (fit : a+2*n ≤ k)
    (later : repeated (Travel.sample L k u) a n)
    (earlier : ¬repeated (Travel.sample L k t) a n) :
    ∃ v, a-1 ≤ v ∧ v+2 ≤ a+2*n ∧ seen L k t u v := by
  by_contra no
  apply earlier
  intro i hi
  by_contra miss
  obtain ⟨j,v,l,b,d,e,w,_⟩ := from_new law hk ht le (by omega)
    (by omega) (later i hi) miss
  exact no ⟨v,by omega,by omega,j,l,b,w⟩

def Needed (L : Set Pos) (k : ℕ) : Prop :=
  (∃ v, 1 ≤ v ∧ v ≤ 4 ∧ seen L k 1 (horizon k) v) ∧
  (∃ v, 5 ≤ v ∧ v ≤ 6 ∧ seen L k 1 (horizon k) v) ∧
  (∃ v, 7 ≤ v ∧ v ≤ 12 ∧ seen L k 2 (horizon k) v)

theorem three_bands (law : IsPSet L) (align : 465585120 ∣ k+1)
    (fin : ∀ r, 2 ≤ r → r ≤ 13 → (Probe L 1 k r ↔ r%2=0)) :
    Needed L k := by
  have h := Nat.le_of_dvd (by omega : 0 < k+1) align
  have hk : 5 ≤ k := by omega
  have stop : 2 ≤ horizon k := by unfold horizon;omega
  have yes (a n : ℕ) (lo : 2 ≤ a) (ev : a%2=0) (hi : a+2*n ≤ 14) :
      repeated (Travel.sample L k (horizon k)) a n := by
    intro i g
    rw [edge,quick law hk (by omega),quick law hk (by omega),
        fin _ (by omega) (by omega),fin _ (by omega) (by omega)]
    omega
  obtain ⟨x,y⟩ := first_sample law (dvd_trans (by decide : 55440 ∣ 465585120) align)
  have x1 : ¬repeated (Travel.sample L k 1) 2 2 :=
    fun p => (p 0 (by decide)).2 (x (p 0 (by decide)).1 (p 1 (by decide)).1)
  have x2 : ¬repeated (Travel.sample L k 1) 6 1 :=
    fun p => (p 0 (by decide)).2 (y (p 0 (by decide)).1)
  have x3 : ¬repeated (Travel.sample L k 2) 8 3 := by
    intro p
    apply SecondStrip.second law align
    intro r l u
    have e := p ((r-8)/2) (by omega)
    by_cases b : r%2=0
    · have w := e.1
      rw [show 8+2*((r-8)/2)=r by omega] at w
      exact iff_of_true w b
    have w := e.2
    rw [show 8+2*((r-8)/2)+1=r by omega] at w
    exact iff_of_false w b
  have make (a n t : ℕ) (t1 : 1 ≤ t) (t2 : t ≤ 2) (lo : 2 ≤ a)
      (ev : a%2=0) (hi : a+2*n ≤ 14) (bad : ¬repeated (Travel.sample L k t) a n) :
      ∃ v, a-1 ≤ v ∧ v ≤ a+2*n-2 ∧ seen L k t (horizon k) v := by
    obtain ⟨v,b,d,w⟩ := band_key law hk t1 (by omega) (by omega)
      (by omega) (yes a n lo ev hi) bad
    exact ⟨v,b,by omega,w⟩
  exact ⟨make 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) x1,
    make 6 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) x2,
    make 8 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) x3⟩

def live (L : Set Pos) (k b : ℕ) : Prop :=
  (b/2)%2=0 ∧ (P L (2*(2*k-1)) b ∨ P L (2*(2*k-1)+1) b)

theorem physical_three (law : IsPSet L) (hk : 14 ≤ k) (h : Needed L k) :
    ∃ b c d, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ live L k b ∧ live L k c ∧ live L k d ∧
      2*(2*k*5)-3 ≤ d := by
  obtain ⟨⟨r,_,r1,i,i1,_,p⟩,⟨s,s0,s1,j,j1,_,q⟩,⟨v,v0,v1,m,m1,_,w⟩⟩ := h
  obtain ⟨b,f⟩ := attach law (by omega) i1 p
  obtain ⟨c,g⟩ := attach law (by omega) j1 q
  obtain ⟨d,h⟩ := attach law (by omega) (by omega) w
  refine ⟨b,c,d,?_,?_,?_,f.real,g.real,h.real,?_⟩
  · rintro rfl
    have := (f.unique g (by omega) (by omega)).2
    omega
  · rintro rfl
    have := (f.unique h (by omega) (by omega)).2
    omega
  · rintro rfl
    have := (g.unique h (by omega) (by omega)).2
    omega
  have z := (lower_upper h (by omega)).1
  have := Nat.mul_le_mul_left (2*k) (show 5 ≤ 2*m+1 by omega)
  omega

theorem course_keys (law : IsPSet L) (none : ¬Family) (b : ℕ) :
    ∃ q : Course, (∀ k, q.has k → b < k ∧ 465585120 ∣ k+1 ∧
      Needed L k ∧ SecondStrip.Three L k ∧ TwoCreations L k ∧ SecondStrip.Late L k) ∧
      ∀ u : ℕ, ∃ k>u, q.has k ∧ k.Prime := by
  obtain ⟨q,h,r⟩ := primeRows law none 19 b
  refine ⟨q,?_,fun u => (r u).1⟩
  intro k hk
  obtain ⟨big,al,w⟩ := h k hk
  have md := SecondStrip.align19 al
  exact ⟨by omega,md,three_bands law md (fun r l hi => w.1 r l (by omega)),
    SecondStrip.required law al w⟩

theorem family_of_keys (law : IsPSet L) (b : ℕ)
    (absent : ∀ k, b < k → k.Prime → 465585120 ∣ k+1 → ¬Needed L k) : Family := by
  by_contra none
  obtain ⟨q,h,r⟩ := course_keys law none b
  obtain ⟨k,_,hk,pr⟩ := r b
  obtain ⟨big,d,p,_⟩ := h k hk
  exact absent k big pr d p

#print axioms band_key
#print axioms three_bands
#print axioms physical_three
#print axioms course_keys
#print axioms family_of_keys

end BCert.Row12.Falling
