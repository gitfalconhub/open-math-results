import SingleRule
import SingleBuild

namespace BCert.Single

structure Plan where
  s : List ℕ
  a : ℕ
  p : ℕ
  goal : Claim
  deriving Repr, DecidableEq

def Plan.checked (b : Book) (u : Plan) : Bool :=
  validates b (Build.mark b u.s u.a u.p) u.s u.a u.p u.goal

def names (ps : List Plan) := ps.map Plan.s

def triples (n : ℕ) : List (List ℕ) :=
  (List.range' 1 n).flatMap fun c =>
    (List.range' 1 (c-1)).flatMap fun b =>
      (List.range' 1 (b-1)).map fun a => [c,b,a]

def Census (n : ℕ) (ps : List Plan) : Prop :=
  ∃ b, valid b 0 = true ∧
    ((triples n).all fun s => test b s (decide (s ∈ names ps))) = true ∧
    (ps.all (Plan.checked b)) = true

variable {n a b c : ℕ} {ps : List Plan}

theorem triple_mem (ha : 0 < a) (ab : a < b) (bc : b < c) (cn : c ≤ n) :
    [c,b,a] ∈ triples n := by
  refine List.mem_flatMap.mpr ⟨c,memRange (by omega) (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b,memRange (by omega) (by omega),?_⟩
  exact List.mem_map.mpr ⟨a,memRange (by omega) (by omega),rfl⟩

theorem census_iff (h : Census n ps) (ha : 0 < a) (ab : a < b) (bc : b < c) (cn : c ≤ n) :
    Good (members [c,b,a]) ↔ [c,b,a] ∈ names ps := by
  obtain ⟨t,ok,all,_⟩ := h
  have z := List.all_eq_true.mp all _ (triple_mem ha ab bc cn)
  rw [correct ok (by simp;omega) z,decide_eq_true_eq]

theorem claim (h : Census n ps) {u : Plan} (m : u ∈ ps) :
    Good (members u.s) ∧ u.goal.means u.s := by
  obtain ⟨t,ok,_,all⟩ := h
  exact sound ok (List.all_eq_true.mp all u m)

theorem report (h : Census n ps) {s : List ℕ} (m : s ∈ names ps) :
    ∃ u ∈ ps, u.s = s ∧ Good (members s) ∧ u.goal.means s := by
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp m
  exact ⟨u,mem,rfl,claim h mem⟩

#print axioms triple_mem
#print axioms census_iff
#print axioms claim
#print axioms report
end BCert.Single
