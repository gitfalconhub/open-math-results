import RouteTally

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

namespace Track

variable {p : Field} {r x a n : Nat} {lo hi : Word} {q : Evidence}

def band (a n : Nat) := a+2*n+2

theorem crosses (h : phase p r a) (hr : 3≤r) (ev : r%2=0)
    (ha : a%2=0) (le : x≤a+1) {t : Nat} (lo : a+2≤t) :
    x+r+1≤dest p r t := by
  rw [dest,front_at h hr ev (by omega),h t (by omega)]
  split <;> omega

theorem certified (l : Laws p) (hr : 3≤r) (hx : r+5≤x) (le : x≤a+1)
    (h : phase p r a) (ev : r%2=0) (ha : a%2=0)
    (v : Valid p r q) (b : Bounds p r x (band a n) q lo hi) :
    tally lo a n ≤ changes (GapCut.sample (p.E r) a) 0 n ∧
    changes (GapCut.sample (p.E r) a) 0 n ≤ tally hi a n ∧
    changes (GapCut.sample (p.E r) a) 0 n ≤ greedy hi a n := by
  have u : ∀ t, a+2≤t → t<a+2*n+2 → coversAt p r lo hi t :=
    fun _ ht lt => envelope l hr hx v b (by omega) lt (crosses h hr ev ha le ht)
  refine ⟨?_,?_,?_⟩
  · rw [←tally_correct h hr ev ha]
    exact tally_mono fun t e f => (u t e f).1
  · rw [←tally_correct h hr ev ha]
    exact tally_mono fun t e f => (u t e f).2
  apply largest
  intro i z
  unfold allowed GapCut.sample
  rw [show a+2*(i+1)=a+2*i+2 by omega]
  have g := signed_pair h hr ev ha i
  constructor
  · intro c d
    apply (u _ (by omega) (by omega)).2
    apply g.1.mpr
    rw [short,rise,Nat.add_sub_cancel]
    exact ⟨fun m => (by omega : ¬(a+2*i+2)%2=1) ((front_at h hr ev (by omega)).mp m),c,d⟩
  intro c d
  apply (u _ (by omega) (by omega)).2
  apply g.2.mpr
  rw [long,fall,show a+2*i+3-1=a+2*i+2 by omega,Nat.add_sub_cancel]
  exact ⟨(front_at h hr ev (by omega)).mpr (by omega),c,d⟩

#print axioms crosses
#print axioms certified
end Track
end
end BCert.RiseTransfer
