import PackGrid
import FastBound

/-! Uniform time tests for both nonzero residues of k. No concrete
value of the time b, or values of earlier final words, are fixed. -/
namespace BCert.Counterflow
open BCert.Advance (Field Laws Regular toggleD)
open BCert.Advance.Fast (count)

structure Temperature (L : Field) : Prop where
  law : Laws L
  odd : ∀ m j, 7 ≤ m → m%2=1 → m*count m ≤ j → Regular L m j
  even : ∀ m j, 8 ≤ m → m%2=0 → (m-1)*count (m-1)+1 ≤ j → Regular L m j
  clear : ∀ m j, 17 ≤ m → m%2=1 → m*(count m-1) < j → j%2=0 → ¬L.E m j

def mate (a : Nat) := a+1-a%2
def day (a t : Nat) := (1+t+a/3)%2

def ready (a t z : Nat) : Bool :=
  site a t z && site (mate a) t z &&
    decide (t+1 ≤ mate a/3+2*((mate a-1)/6))

def swept (a t z : Nat) : Bool :=
  site a t z && decide (a%2=1 ∧ z%2=0 ∧ t ≤ a/3+2*((a-1)/6))

def running (a t z : Nat) : Bool :=
  site a t z && decide (a%2=1 ∧ day a t=0 ∧ t+1 ≤ a/3+2*((a+1)/6))

variable {a b i s t z : Nat} {L : Field}

theorem gate (p : Interior b i s) (h : site a t z = true) :
    (col b i s t z / (i-a))%2 = day a t := by
  rw [quotient p h]
  have ht := (of_decide_eq_true h).2.1
  have big := p.large
  have ev := p.even
  unfold quo day
  omega

theorem byTime (p : Interior b i s) (h : site a t z = true) (oa : a%2=1) :
    count (i-a)+2*((a-1)/6) ≤ b := by
  have ha := (of_decide_eq_true h).1
  have big := p.large
  have ev := p.even
  have sz := p.size
  unfold count
  omega

theorem phase (u : Temperature L) (p : Interior b i s) (h : ready a t z = true) :
    Regular L (i-a) (col b i s t z) := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨loc,best⟩,time⟩ := h
  have ha := (of_decide_eq_true loc).1
  have big := p.large
  have ev := p.even
  have sz := p.size
  have bound := byTime p best (by unfold mate;omega)
  have early := Nat.mul_le_mul_left (i-mate a)
    (show count (i-mate a) ≤ quo b (mate a) t by unfold quo;omega)
  have test := (bounds p best).1
  by_cases odd : a%2=1
  · rw [show mate a = a by unfold mate;omega] at early test
    exact u.odd _ _ (by omega) (by omega) (by omega)
  rw [show i-mate a=i-a-1 by unfold mate;omega] at early test
  exact u.even _ _ (by omega) (by omega) (by omega)

theorem noEven (u : Temperature L) (p : Interior b i s) (h : swept a t z = true) :
    ¬L.E (i-a) (col b i s t z) := by
  simp only [swept,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨loc,odd,ez,time⟩ := h
  have ha := (of_decide_eq_true loc).1
  have big := p.large
  have ev := p.even
  have sz := p.size
  have test := (bounds p loc).1
  have bound := byTime p loc odd
  have early := Nat.mul_le_mul_left (i-a)
    (show count (i-a)-1 ≤ quo b a t by unfold quo;omega)
  exact u.clear _ _ (by omega) (by omega) (by omega) ((parity p).trans ez)

theorem oddD (u : Temperature L) (p : Interior b i s) (h : running a t z = true) :
    L.D (i-a) (col b i s t z) ↔ z%2=1 := by
  simp only [running,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨loc,odd,q,time⟩ := h
  obtain ⟨ha,ht,_⟩ := of_decide_eq_true loc
  have big := p.large
  have ev := p.even
  have sz := p.size
  have bq : 4 ≤ quo b a t := by unfold quo;omega
  have eq : quo b a t % 2 = 0 := by rwa [← quotient p loc,gate p loc]
  have sm : quo b a t < i-a-1 := by unfold quo;omega
  have bd : count (i-a-2) ≤ quo b a t := by unfold count quo;omega
  have prior (x : Nat) (lo : (i-a)*quo b a t ≤ x) : Regular L (i-a-1) x := by
    have e := Nat.mul_le_mul_left (i-a-2) bd
    have t2 : (i-a)*quo b a t = (i-a-2)*quo b a t + 2*(quo b a t) := by
      rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2≤i-a)]
    apply u.even _ _ (by omega) (by omega)
    rw [show i-a-1-1=i-a-2 by omega]
    omega
  have ⟨low,high⟩ := bounds p loc
  rw [toggleD u.law (by omega : 3 ≤ i-a) (by omega) bq eq sm prior
    (Nat.le_of_lt low) high,parity p]

end BCert.Counterflow
open BCert.Counterflow
#print axioms gate
#print axioms byTime
#print axioms phase
#print axioms noEven
#print axioms oddD
