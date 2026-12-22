import ExtensionExamples

namespace BCert.Single.Examples

def at73 : Pattern := ⟨[73,4],513,584,
  0x104000104040105040500000105000808000109000809010009010108080801080a0a08000200020200000a000002000000020202000604000001000006040004,
  0x404000000000404000004040004040400000004000004040000040404040000040400040000040400040400000004000000000004040404040400040404000004000004040004,900,584⟩

def at81 : Pattern := ⟨[81,4],545,648,
  0x1050405050505050900010801000108010908080909090109090109080a0008080208020802020a020a000802020002020200000200020000040402000604020c04040504,
  0x40004000400040004040000040404040404040400000000000000000404000004000400040004000000000000040000040000000400000400040004040004000400040400040404000404000404040404,900,648⟩

def confinement (e : Pattern) : Prop :=
  e.start ≤ 600 ∧ 0 < e.period ∧ 8 ∣ e.period ∧
    ∀ r ∈ List.range e.period, e.later.testBit r = true → r % 8 = 2

instance (e : Pattern) : Decidable (confinement e) := by unfold confinement;infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem checked : ∃ b, valid b 0=true ∧ verify b at73=true ∧ verify b at81=true ∧
    confinement at65 ∧ confinement at73 ∧ confinement at81 := by
  exact ⟨Build.box 83 4 2 84,by native_decide⟩

private theorem recover {e : Pattern} {b : Book}
    (hb : valid b 0=true) (h : verify b e=true) :
    Good (members e.seed) ∧ e.Exact ∧ e.Optimal := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  have good := (correct hb h.1.1.2 h.1.2).mpr rfl
  have ex := Pattern.exact_of_check hb good h.2
  exact ⟨good,ex,Pattern.minimal ex h.1.1.1⟩

theorem two_more : (Good (members at73.seed) ∧ at73.Exact ∧ at73.Optimal) ∧
    (Good (members at81.seed) ∧ at81.Exact ∧ at81.Optimal) := by
  obtain ⟨_,h,u,v,_⟩ := checked
  exact ⟨recover h u,recover h v⟩

def Barrier (s : List ℕ) := Good (members s) ∧ ∀ n ≥ 600, Extends s n → n%8=2

theorem confine {e : Pattern} (g : Good (members e.seed) ∧ e.Exact ∧ e.Optimal)
    (c : confinement e) : Barrier e.seed := by
  obtain ⟨hs,hp,dv,all⟩ := c
  refine ⟨g.1,?_⟩
  intro n big hit
  have q := (g.2.1 n (by omega)).mp hit
  rw [Pattern.predicts,if_neg (by omega)] at q
  have y := all _ (List.mem_range.mpr (Nat.mod_lt n hp)) q
  rwa [Nat.mod_mod_of_dvd n dv] at y

theorem masks {k : ℕ} (h : k=65 ∨ k=73 ∨ k=81) : Barrier [k,4] := by
  obtain ⟨_,_,_,_,u,v,w⟩ := checked
  rcases h with rfl|rfl|rfl
  · exact confine results.2.1 u
  · exact confine two_more.1 v
  exact confine two_more.2 w

#print axioms checked
#print axioms two_more
#print axioms confine
#print axioms masks
end BCert.Single.Examples
