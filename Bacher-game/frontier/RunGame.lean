import TailEvent
import Stair
import PulseGame

/-!
The ordinary Bacher row. At every interior site, a contribution to
the increase in the run count has an odd-pair witness. The choice
of preceding rows changes at n+r=k. This covers the full half-word.
-/
namespace BCert.Row12.Powers
open BCert.Second BCert.Second.Trace BCert.Window BCert.Window.Runs
open BCert.Row12.Warm Travel Progression
open scoped Classical
variable {L : Set Pos} {k a n r b t N : ℕ} {c : ℕ → ℕ}

/-- Aggregate from any even time, including all corrections. -/
theorem flowBound (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (fit : a+b<k)
    (ht : 2≤t) (ev : t%2=0) (endpt : endTime k=t+2*N) :
    Ends.edges (Ends.atHeap L k) a (a+b) + journey (field L) (2*k) t N (a+b) +
        2*allSteps clears (field L) (2*k) t N a b ≤
    changes (band (field L) (2*k) t) a b + journey (field L) (2*k) t N a +
        2*allSteps attacks (field L) (2*k) t N a b := by
  rw [actualCount law hk ha,endpt]
  exact runCost (secondLaws law) (by omega) ht ev ha (by omega) N

def alarm (L : Set Pos) (k n r : ℕ) :=
  if r+n<k then Mark L k n r else
    birthD (field L) (2*k) (mid k n r) ∨ cutD (field L) (2*k) (slot k (n+1) r)

theorem farEvent (law : IsPSet L) (hk : 8≤k) (hr : 1≤r) (fit : r<k)
    (hn : 1≤n) (fin : n<Early.horizon k) (right : k≤r+n) :
    (light (Travel.sample L k) n r → birthD (field L) (2*k) (mid k n r)) ∧
    (rip (Travel.sample L k) n r → cutD (field L) (2*k) (slot k (n+1) r)) := by
  have tg := tailGates hk hr fit hn (by unfold Early.horizon at fin;omega) right
  have big := mid_bound (r:=r) hn (by omega : 3≤k)
  have rightNow := slot_mid k n r
  have q := forces (secondLaws law) (i:=2*k) (t:=2*n) (by omega) (by omega) (by omega)
    hr (by omega)
  have eq : 2*n+2=2*(n+1) := by omega
  rw [eq] at q
  constructor
  · rintro ⟨a,b,c⟩
    by_contra bad
    exact no_birth (secondLaws law) (dRule law) (by omega) big tg.base tg.first tg.second
      bad (q.2.2.1 b a c)
  rintro ⟨a,b,c,_⟩
  by_contra bad
  apply no_split (secondLaws law) (dRule law) (by omega : 6≤2*k)
    (by omega : 2*(2*k)+4≤ slot k (n+1) r) (by rw [rightNow];exact tg.next) bad
  rw [rightNow]
  exact q.2.2.2 b a c

theorem located (law : IsPSet L) (hk : 8≤k) (hr : 1≤r) (fit : r<k)
    (hn : 1≤n) (fin : n<Early.horizon k)
    (h : errorAt (Travel.sample L k) n r) : alarm L k n r := by
  unfold alarm
  split
  · rename_i left
    by_contra no
    rcases h with ⟨_,on,off⟩|⟨u,v,w,z⟩
    · exact off (carryOne law hn hr left no on)
    exact v (nextOne law hn hr left no u w z)
  rename_i right
  exact h.imp (farEvent law hk hr fit hn fin (by omega)).1
    (farEvent law hk hr fit hn fin (by omega)).2

/-- Choose a different sampling time at each site without adding
a separate term for every adjacent pair of unequal sampling times. -/
theorem stairBound (law : IsPSet L) (hk : 5≤k) (ha : 1≤a)
    (slope : Steps c (Early.horizon k)) (b : ℕ) :
    Ends.edges (Ends.atHeap L k) a (a+b) +
        Runs.bit (Ends.atHeap L k a) + Runs.bit (Ends.atHeap L k (a+b)) ≤
      2*runCount (diag (Travel.sample L k) c) a b +
        2*total (charged (Travel.sample L k) c a b) 0 (Early.horizon k) := by
  have same (r : ℕ) : Ends.atHeap L k r ↔ Travel.sample L k (Early.horizon k) r := by
    unfold Ends.atHeap Travel.sample E
    rw [show 2*(2*k)=4*k by ring,show 2*slot k (Early.horizon k) r=4*(2*k*Early.horizon k+r)
      by unfold slot;ring]
  rw [actualCount law hk ha,propext (same a),propext (same (a+b))]
  exact Runs.variation slope (Travel.sample L k) a b

#print axioms flowBound
#print axioms farEvent
#print axioms located
#print axioms stairBound
end BCert.Row12.Powers
