import PairRecovery
import PairData
import ExtensionBounds
import PairExceptions

namespace BCert.LocalWindow
open Single

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem coverage : ∃ old b, valid old 0=true ∧ check old b 82=true ∧
    allPairs old b 82 plans=true := by
  exact ⟨Single.Build.box 82 82 0 82,
    Build.make (Single.Build.box 82 82 0 82) 82 plans,by native_decide⟩

theorem below {m k : ℕ} (pos : 0 < m) (lt : m < k) (sm : k < 83)
    (g : Good (members [k,m])) : Unbounded [k,m] := by
  obtain ⟨_,_,base,valid,all⟩ := coverage
  exact (every_pair base valid all pos lt (by omega) g).1

/-- Every infinite good superset of a positive pair supplies arbitrarily
    large additions meeting both divisibility constraints. -/
theorem obstruction {m k : ℕ} (pos : 0 < m) (lt : m < k)
    (neg : ¬Recurrent [k,m]) : Copies.Bounded (members [k,m]) := by
  intro T g sub
  by_contra inf
  apply neg
  intro M
  obtain ⟨i,hi⟩ := Two.anchor g pos (sub (by simp [members]))
  obtain ⟨j,hj⟩ := Two.anchor g (lt_trans pos lt) (sub (by simp [members]))
  have h : ∃ n ∈ T, i+j+k+M < n := by
    by_contra! le
    exact inf ((Set.finite_Iic (i+j+k+M)).subset (fun n hn => le n hn))
  obtain ⟨n,hn,big⟩ := h
  refine ⟨n,by omega,⟨by omega,by simp;omega,subset_good g ?_⟩,?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|mem
    · exact hn
    exact sub mem
  intro a mem
  simp at mem
  rcases mem with rfl|rfl
  · exact (hj n (by omega) hn).mp
  exact (hi n (by omega) hn).mp

theorem fails {k : ℕ} (e : k=65 ∨ k=73 ∨ k=81) : ¬Recurrent [k,4] := by
  intro recurs
  obtain ⟨n,gt,hit,ok⟩ := recurs 600
  have h := (Examples.masks e).2 n (by omega) hit
  have := ok 4 (by simp) (by omega)
  omega

theorem gate_iff {m k : ℕ} (pos : 0 < m) (lt : m < k) (sm : k < 83)
    (g : Good (members [k,m])) : Recurrent [k,m] ↔ ¬exceptional [k,m] := by
  obtain ⟨_,_,base,v,all⟩ := coverage
  refine ⟨?_,(every_pair base v all pos lt (by omega) g).2⟩
  intro h e
  simp [exceptional] at e
  have eq : m=4 := by omega
  subst m
  exact fails (by omega : k=65 ∨ k=73 ∨ k=81) h

theorem contrast {k : ℕ} (e : k=65 ∨ k=73 ∨ k=81) :
    Good (members [k,4]) ∧ Unbounded [k,4] ∧ Copies.Bounded (members [k,4]) := by
  have g := (Examples.masks e).1
  exact ⟨g,below (by decide) (by omega) (by omega) g,
    obstruction (by decide) (by omega) (fails e)⟩

/-- Among all good pairs, the least possible larger member giving only
    finitely many individual additions is 83. The example has 60. -/
theorem least :
    (∀ m k : ℕ, 0 < m → m < k → Good (members [k,m]) → ¬Unbounded [k,m] → 83 ≤ k) ∧
    Good (members [83,4]) ∧ ¬Unbounded [83,4] ∧
    ExactList [83,4] Examples.early83 ∧ Examples.early83.Nodup ∧
    Examples.early83.length=60 ∧ 616 ∈ Examples.early83 ∧
    (∀ x ∈ Examples.early83, 0 < x ∧ x ≤ 616) := by
  refine ⟨?_,Examples.results.2.2.1,exact_bounded Examples.sixty,Examples.sixty,
    Examples.detail.1,Examples.detail.2.1,Examples.detail.2.2.1,Examples.detail.2.2.2.1⟩
  intro m k pos lt g fin
  by_contra! small
  exact fin (below pos lt small g)

#print axioms coverage
#print axioms below
#print axioms obstruction
#print axioms fails
#print axioms gate_iff
#print axioms contrast
#print axioms least
end BCert.LocalWindow
