import RiseReach
import RiseGreedy
import RiseTerminal

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! The two orientations of an ordinary change have different
physical sites. They give permissions for the greedy bound. -/

def project (p : Field) (r x a : Nat) (seed : Word) (n : Nat) :=
  cap (fun j => reached p r x seed (a+2*j+2))
      (fun j => reached p r x seed (a+2*j+3)) n

variable {p : Field} {r x a : Nat} {seed : Word}

theorem permissions (l : Laws p) (hr : 3≤r) (hx : r+5≤x) (le : x≤a+1)
    (h : phase p r a) (ev : r%2=0) (ha : a%2=0) (s : starts p r x seed)
    (j : Nat) :
    allowed (fun i => reached p r x seed (a+2*i+2))
      (fun i => reached p r x seed (a+2*i+3)) (GapCut.sample (p.E r) a) j := by
  unfold allowed GapCut.sample
  rw [show a+2*(j+1)=a+2*j+2 by omega]
  constructor
  · intro u v
    apply marked l hr hx s (by omega)
    left
    rw [short,rise,Nat.add_sub_cancel]
    exact ⟨fun g => (by omega : ¬(a+2*j+2)%2=1) ((front_at h hr ev (by omega)).mp g),u,v⟩
  intro u v
  apply marked l hr hx s (by omega)
  right; left
  rw [long,fall,show a+2*j+3-1=a+2*j+2 by omega,Nat.add_sub_cancel]
  exact ⟨(front_at h hr ev (by omega)).mpr (by omega),u,v⟩

theorem projected (l : Laws p) (hr : 3≤r) (hx : r+5≤x) (le : x≤a+1)
    (h : phase p r a) (ev : r%2=0) (ha : a%2=0) (s : starts p r x seed)
    (n : Nat) :
    changes (GapCut.sample (p.E r) a) 0 n ≤ project p r x a seed n :=
  largest (fun i _ => permissions l hr hx le h ev ha s i)

#print axioms permissions
#print axioms projected
end
end BCert.RiseTransfer
