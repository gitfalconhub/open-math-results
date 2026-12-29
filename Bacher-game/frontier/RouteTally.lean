import RouteEnvelope
import RiseProject

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

namespace Track

def tally (w : Word) (a n : Nat) :=
  total (fun i => bit (w (a+2*i+2)) + bit (w (a+2*i+3))) 0 n

def greedy (w : Word) (a n : Nat) :=
  cap (fun i => w (a+2*i+2)) (fun i => w (a+2*i+3)) n

variable {p : Field} {r x a n : Nat} {lo hi : Word} {q : Evidence}

theorem signed_pair (h : phase p r a) (hr : 3≤r) (ev : r%2=0) (ha : a%2=0)
    (i : Nat) :
    (arrives p r (a+2*i+2) ↔ short p r (a+2*i+2)) ∧
    (arrives p r (a+2*i+3) ↔ long p r (a+2*i+3)) := by
  have m : ¬front p r (a+2*i+2) :=
    fun v => (by omega : ¬(a+2*i+2)%2=1) ((front_at h hr ev (by omega)).mp v)
  have u : ¬p.E (r-1) (a+2*i+2) :=
    fun v => (by omega : ¬(a+2*i+2)%2=1) ((h _ (by omega)).mp v)
  have w : front p r (a+2*i+3) := (front_at h hr ev (by omega)).mpr (by omega)
  simp [arrives,short,long,carry,m,u,w]

theorem tally_correct (h : phase p r a) (hr : 3≤r) (ev : r%2=0)
    (ha : a%2=0) (n : Nat) :
    tally (arrives p r) a n = changes (GapCut.sample (p.E r) a) 0 n := by
  unfold tally changes
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have z := signed_pair h hr ev ha n
    rw [total,total,Nat.zero_add,ih,pair h hr ev ha,z.1,z.2]

theorem tally_mono (h : ∀ t, a+2≤t → t<a+2*n+2 → lo t → hi t) :
    tally lo a n ≤ tally hi a n := by
  have b : ∀ t, a+2≤t → t<a+2*n+2 → bit (lo t)≤bit (hi t) := by
    intro t l u
    by_cases c : lo t
    · simp [bit,c,h _ l u c]
    simp [bit,c]
  clear h
  unfold tally
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,Nat.zero_add]
    exact Nat.add_le_add (ih fun t e f => b t e (by omega))
      (Nat.add_le_add (b _ (by omega) (by omega)) (b _ (by omega) (by omega)))

#print axioms signed_pair
#print axioms tally_correct
#print axioms tally_mono
end Track
end
end BCert.RiseTransfer
