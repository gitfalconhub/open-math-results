import PinWindow

/-! The rectangular application of PinWindow, widened from the local SixLag
and SixGame stencils. We read three crossed inputs at one column.
-/
namespace BCert.Row12.LeftCertificate.ThreePins
open BCert.Row12.LeftCertificate.Pin (clearE clearD)

def band (a z : Nat) : Bool := 2 ≤ a && a ≤ 8 && 4 ≤ z && z ≤ 9
def view (a z : Nat) : Bool := 2 ≤ a && a ≤ 7 && 1 ≤ z && z ≤ 6

structure Laws (p : Field) (R S : Nat → Nat → Prop) : Prop where
  obs : ∀ a z, view a z = true →
    (p.T a z ↔ ¬p.T (a+1) z ∧ ¬p.E a (z+a) ∧ ¬p.T a (z-1))
  exclE : ∀ a z, band a z = true → p.E a z → clearE p a z
  exclD : ∀ a z, band a z = true → p.D a z → clearD p a z
  off : ∀ a z, band a z = true → a%2=1 → z%2=0 → ¬p.E a z
  odd : ∀ a z, band a z = true → z%2=1 → (p.E a z ↔ clearE p a z)
  diagonal : ∀ a z, band a z = true → a%2=1 ∨ z%2=1 → (p.D a z ↔ clearD p a z)
  mixed : ∀ a z, band a z = true →
    (p.H a z ↔ ¬p.D (a+1) z ∧ ¬p.H (a+1) z ∧ ¬p.H a (z-1) ∧ ¬p.E a z)
  gateE : ∀ a z, band a z = true → R a z → ¬p.E a z ∧ (clearD p a z → p.D a z)
  gateH : ∀ a z, band a z = true → S a z → ¬p.D a z ∧ (clearE p a z → p.E a z)

open BCert.Row12.LeftCertificate.Pin (array ordinary mixed clearE clearD room Window)
variable {L : Set Pos} {N k r a z i : ℕ}

private theorem settled (law : IsPSet L) (R : Window N r) (ha : a≤8)
    (hi : 0 < i) (sm : i≤2*r+13) : Phase L i (N-a) := by
  have h := R.size
  rw [sq] at h
  have bound (x : ℕ) (hx : x ≤ i+1) : x^2+i+1 ≤ N-a := by
    have s := Nat.mul_le_mul (show x ≤ 2*r+20 by omega)
      (show x ≤ 2*r+20-2 by omega)
    have enough := Nat.mul_le_mul_right (2*r+20) (by omega : 2 ≤ 2*r+20)
    rw [Nat.mul_sub,Nat.mul_two] at s
    rw [sq]
    omega
  apply tail law hi
  unfold T
  split <;> apply bound <;> omega

private theorem rawE (law : IsPSet L) (W : Window N r) (h : band a z = true) :
    (array L N r).E a z ↔
      clearE (array L N r) a z ∧ ¬ordinary L N r a z := by
  have space := room W
  simp [band] at h
  simp only [array, clearE,ordinary]
  rw [Triangle.edgeE law (by omega : 2 ≤ N-a) (by omega : N-a < N+(2*r-4)+z),
    show N-a-1=N-(a+1) by omega,show N+(2*r-4)+z-1=N+(2*r-4)+(z-1) by omega,
    show N+(2*r-4)+z-(N-a)=2*r-4+z+a by omega]
  tauto

private theorem rawD (law : IsPSet L) (W : Window N r) (h : band a z = true) :
    (array L N r).D a z ↔
      clearD (array L N r) a z ∧ ¬Pin.mixed L N r a z := by
  have space := room W
  simp [band] at h
  simp only [array,clearD,Pin.mixed]
  rw [Triangle.edgeD law (by omega : 2 ≤ N-a) (by omega : N-a < N+(2*r-4)+z),
    show N-a-1=N-(a+1) by omega,show N+(2*r-4)+z-1=N+(2*r-4)+(z-1) by omega,
    show N+(2*r-4)+z-(N-a)=2*r-4+z+a by omega]
  tauto

private theorem crossed (law : IsPSet L) (W : Window N r) (h : band a z = true)
    (off : a%2=1 ∨ z%2=1) :
    (ordinary L N r a z ↔ a%2=1 ∧ z%2=0) ∧ ¬Pin.mixed L N r a z := by
  have even := W.even
  have space := room W
  have hr := W.start
  simp [band] at h
  have m := settled law W (by omega : a≤8)
    (by omega : 0 < 2*r-4+z+a) (by omega)
  by_cases u : (2*r-4+z+a)%2=1
  · rw [Phase,if_pos u] at m
    exact ⟨m.1.trans (by omega),m.2.2⟩
  rw [Phase,if_neg u,if_pos (by omega)] at m
  exact ⟨iff_of_false m.1 (by omega),m.2.2⟩

theorem application (law : IsPSet L) (W : Window N r) :
    Laws (array L N r) (ordinary L N r) (Pin.mixed L N r) := by
  have space := room W
  have hr := W.start
  have apart (a z : ℕ) (h : band a z = true) (m : Pin.mixed L N r a z) :
      ¬ordinary L N r a z := by
    simp [band] at h
    exact ((Triangle.edgeH law (by omega) (by omega)).mp m).2.2.2.2
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a z h
    simp [view] at h
    have q : (2*N+(2*r-4)+z-1)/(N-a) = 2 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have gate := evenBan law (by omega : 0 < N-a) (by rw [q] :
      (2*N+(2*r-4)+z-1)/(N-a)%2=0)
    simp only [array]
    rw [stepE law (by omega : 2 ≤ N-a) (by omega),iff_true_intro gate,and_true,
      show N-a-1=N-(a+1) by omega,
      show 2*N+(2*r-4)+z-1=2*N+(2*r-4)+(z-1) by omega,
      show 2*N+(2*r-4)+z-(N-a)=N+(2*r-4)+(z+a) by omega]
    tauto
  · exact fun _ _ h e => ((rawE law W h).mp e).1
  · exact fun _ _ h e => ((rawD law W h).mp e).1
  · intro a z h u v e
    exact ((rawE law W h).mp e).2 ((crossed law W h (.inl u)).1.mpr ⟨u,v⟩)
  · intro a z h oz
    have c := (crossed law W h (.inr oz)).1
    rw [rawE law W h,c,and_iff_left (by omega)]
  · intro a z h s
    exact (rawD law W h).trans (and_iff_left (crossed law W h s).2)
  · intro a z h
    simp [band] at h
    simp only [array]
    rw [Triangle.bandH law (by omega : 2 ≤ N-a) (by omega) (by omega),
      show N-a-1=N-(a+1) by omega,
      show N+(2*r-4)+z-1=N+(2*r-4)+(z-1) by omega]
  · intro a z h e
    exact ⟨fun q => ((rawE law W h).mp q).2 e,
      fun c => (rawD law W h).mpr ⟨c,fun m => apart a z h m e⟩⟩
  · intro a z h m
    exact ⟨fun q => ((rawD law W h).mp q).2 m,
      fun c => (rawE law W h).mpr ⟨c,apart a z h m⟩⟩

#print axioms application
end BCert.Row12.LeftCertificate.ThreePins
