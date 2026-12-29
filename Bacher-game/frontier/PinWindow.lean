import PinLogic
import DropThree

/-!
Physical interpretation of PinLogic next to the true equal-heaps
diagonal. We need only the small triangle on rows N−2 through N−5.
The crossed inputs on even/even cells use the actual game.
-/
namespace BCert.Row12.LeftCertificate.Pin
variable {L : Set Pos} {N k r a z i : ℕ}

def array (L : Set Pos) (N r : ℕ) : Field where
  E a z := E L (N-a) (N+(2*r-4)+z)
  H a z := H L (N-a) (N+(2*r-4)+z)
  D a z := D L (N-a) (N+(2*r-4)+z)
  T a z := E L (N-a) (2*N+(2*r-4)+z)

structure Window (N r : ℕ) : Prop where
  start : 2 ≤ r
  size : (2*r+20)^2 ≤ N
  even : N%2 = 0

def ordinary (L : Set Pos) (N r a z : ℕ) := E L (2*r-4+z+a) (N-a)
def mixed (L : Set Pos) (N r a z : ℕ) := H L (2*r-4+z+a) (N-a)

theorem room (R : Window N r) : 2*(2*r+20) ≤ N := by
  have h := R.size
  rw [sq] at h
  exact le_trans (Nat.mul_le_mul_right _ (by omega)) h

private theorem settled (law : IsPSet L) (R : Window N r) (ha : a≤5)
    (hi : 0 < i) (sm : i≤2*r+9) : Phase L i (N-a) := by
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
      clearD (array L N r) a z ∧ ¬mixed L N r a z := by
  have space := room W
  simp [band] at h
  simp only [array,clearD,mixed]
  rw [Triangle.edgeD law (by omega : 2 ≤ N-a) (by omega : N-a < N+(2*r-4)+z),
    show N-a-1=N-(a+1) by omega,show N+(2*r-4)+z-1=N+(2*r-4)+(z-1) by omega,
    show N+(2*r-4)+z-(N-a)=2*r-4+z+a by omega]
  tauto

private theorem crossed (law : IsPSet L) (W : Window N r) (h : band a z = true)
    (off : a%2=1 ∨ z%2=1) :
    (ordinary L N r a z ↔ a%2=1 ∧ z%2=0) ∧ ¬mixed L N r a z := by
  have even := W.even
  have space := room W
  have hr := W.start
  simp [band] at h
  have m := settled law W (by omega : a≤5)
    (by omega : 0 < 2*r-4+z+a) (by omega)
  by_cases u : (2*r-4+z+a)%2=1
  · rw [Phase,if_pos u] at m
    exact ⟨m.1.trans (by omega),m.2.2⟩
  rw [Phase,if_neg u,if_pos (by omega)] at m
  exact ⟨iff_of_false m.1 (by omega),m.2.2⟩

theorem application (law : IsPSet L) (W : Window N r) :
    Laws (array L N r) (mixed L N r) := by
  have space := room W
  have hr := W.start
  have apart (a z : ℕ) (h : band a z = true) (m : mixed L N r a z) :
      ¬ordinary L N r a z := by
    simp [band] at h
    exact ((Triangle.edgeH law (by omega) (by omega)).mp m).2.2.2.2
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    simp only [array] at h ⊢
    obtain ⟨u,_,v,_⟩ := (stepE law (by omega) (by omega)).mp h
    rw [show N-2-1=N-3 by omega] at u
    rw [show 2*N+(2*r-4)+0-(N-2)=N+(2*r-4)+2 by omega] at v
    exact ⟨u,v⟩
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
  · intro a z h m
    exact ⟨fun q => ((rawD law W h).mp q).2 m,
      fun c => (rawE law W h).mpr ⟨c,apart a z h m⟩⟩

theorem read (hr : 2 ≤ r) {n : ℕ}
    (x : ∀ j, j<n → (Travel.sample L k 1 (r+j) ↔ j%2=0)) : alt (array L (2*(k+1)) r) n := by
  intro j u
  simp only [array]
  rw [show 2*(k+1)-2=2*k by omega,
    show 2*(2*(k+1))+(2*r-4)+2*j=2*k*(2*1)+2*(r+j) by omega]
  exact x j u

#print axioms application
#print axioms read
end BCert.Row12.LeftCertificate.Pin

