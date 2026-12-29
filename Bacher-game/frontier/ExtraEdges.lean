import ExtraBudget
import ExtraInputs
import LeftDark

/-!
Convert an ordinary one into an oriented retained edge using the
prescribed zeros. At multiples of four the next reading is automatic.
-/
namespace BCert.Row12.Neighbors.Six.Extra
open Counterflow Horizon Powers
variable {L : Set Pos} {k r N x s j : ℕ}

private theorem keepOn (law : IsPSet L) (tr : Tracks L k N)
    (lo : 2 ≤ s) (fit : s≤N) (ev : s%2=0)
    (u : Travel.sample L k (k/3-1) s) (v : earlyLower L k s) :
    ∀ t, k/3-1≤t → Travel.sample L k t s := by
  have big := tr.high
  intro t ht
  rcases lt_trichotomy t (k/3) with lt|eq|gt
  · rwa [show t=k/3-1 by omega]
  · subst t
    exact v
  rw [future law (by omega) (by omega)]
  exact (tr.below s lo fit).mpr ev

private theorem fall (law : IsPSet L) (tr : Tracks L k N)
    (lo : 22 ≤ s+j) (fit : s+j+1≤N) (ev : (s+j)%4=2)
    (both : (read L k s).E 0 3 (22+2*j) ∧ (read L k s).E 0 1 (22+2*j)) :
    kept L k (s+j) = 1 := by
  have h := keepOn law tr (by omega : 2 ≤ s+j) (by omega) (by omega)
    ((beforePrior L k s j).mp both.1) ((prior L k s j).mp both.2)
  exact if_pos (.inr (fun t ht => ⟨h t ht,tr.stableOdd law (by omega) fit (by omega) ht⟩))

private theorem rise (law : IsPSet L) (tr : Tracks L k N)
    (lo : 19 ≤ s+j-1) (fit : s+j≤N) (ev : (s+j)%4=0)
    (u : (read L k s).E 0 3 (22+2*j)) : kept L k (s+j-1) = 1 := by
  have h := keepOn law tr (by omega) fit (by omega) ((beforePrior L k s j).mp u)
    (tr.highBit law (by omega) fit ev)
  exact if_pos (.inl (fun t ht => ⟨tr.stableOdd law lo (by omega) (by omega) ht,
    by rw [Nat.sub_add_cancel (by omega : 1 ≤ s+j)];exact h t ht⟩))

private theorem real (law : IsPSet L) (tr : Tracks L k N)
    (lo : 47≤r) (fit : r+20≤N) : Counterflow.Rules (read L k (r-12)) := by
  have big := tr.high
  have side := tr.side
  exact Counterflow.rules (temperature law)
    (strip (k:=k) (a:=r-12) (by omega) (by omega) (by unfold width fastTime;omega))

theorem anchor47 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=47) (fit : r+20≤N) :
    retained L k (r-2) := by
  have big := tr.high
  have d := Extra47.localStep _ (real law tr (by omega) fit)
    (inputs47 law tr cx shape md fit)
  apply tr.keep law (by omega) (by omega) (by omega)
  intro h
  rw [show r-2+1=r-12+11 by omega] at h
  exact d ((see (a:=r-12) (j:=11) law (by omega) (by omega) (by omega)).mpr h)

theorem bonus75 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=75) (fit : r+20≤N) :
    Credit L k (r-6) := by
  have h := Extra75.localStep _ (real law tr (by omega) fit)
    (inputs75 law tr cx shape md fit)
  unfold Credit
  rw [show r-6+5=r-12+11 by omega,show r-6+13=r-12+19 by omega,
    show r-6+10=r-12+17-1 by omega]
  rcases h with a|b|c
  · exact .inl (fall law tr (by omega) (by omega) (by omega) a)
  · exact .inr (.inl (fall law tr (by omega) (by omega) (by omega) b))
  exact .inr (.inr (rise law tr (by omega) (by omega) (by omega) c))

theorem bonus115 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=115) (fit : r+20≤N) :
    Credit L k (r-6) := by
  have h := Extra115.localStep _ (real law tr (by omega) fit)
    (inputs115 law tr cx shape md fit)
  unfold Credit
  rw [show r-6+5=r-12+11 by omega,show r-6+10=r-12+17-1 by omega]
  rcases h with a|b
  · exact .inl (fall law tr (by omega) (by omega) (by omega) a)
  exact .inr (.inr (rise law tr (by omega) (by omega) (by omega) b))

#print axioms anchor47
#print axioms bonus75
#print axioms bonus115
end BCert.Row12.Neighbors.Six.Extra
