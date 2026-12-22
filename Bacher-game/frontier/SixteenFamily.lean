import SingleFrontier
import PowerSixteen
import PairSixteen
import TripleClass

namespace BCert.Single.Sixteen

def small : List (List ℕ) := [[]] ++ ((List.range' 1 16).map fun x => [x]) ++
  [[8,4,2,1],[16,4,2,1],[16,8,2,1],[16,8,4,1],[16,8,4,2],powers]

def seeds := (names plans) ++ (names pairPlans) ++ small

def countBy (k : ℕ) := (seeds.filter fun s => s.length == k).length

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem complete_list : ∃ b : Book, valid b 0 = true ∧ frontier b seeds 16 = true := by
  exact ⟨Build.box 16 16 16 16,by native_decide⟩

theorem numbers : seeds.length=117 ∧ (seeds.map List.toFinset).Nodup ∧
    countBy 0=1 ∧ countBy 1=16 ∧ countBy 2=60 ∧ countBy 3=34 ∧
    countBy 4=5 ∧ countBy 5=1 ∧
    (seeds.filter (fun s => (kind s).isNone)).length=107 ∧
    (seeds.filter (fun s => decide (kind s=some []))).length=8 ∧
    (seeds.filter (fun s => decide (kind s=some [64,96]))).length=1 ∧
    (seeds.filter (fun s => decide (kind s=some [160,192]))).length=1 ∧
    ∀ s ∈ seeds, s.length ≤ 5 ∧ ∀ x ∈ s, 0 < x ∧ x ≤ 16 := by
  native_decide

theorem support :
    (∀ s ∈ small, s.Sublist powers ∨ ∃ t ∈ names pairPlans, s.Sublist t) ∧
    (∀ s ∈ names pairPlans ++ small, kind s=none) := by
  native_decide

def Outcomes (s : List ℕ) : Prop :=
  Good (members s) ∧
  match kind s with
  | some xs => ExactList s xs
  | none => Unbounded s

theorem listed {s : List ℕ} (m : s ∈ seeds) : Outcomes s := by
  simp only [seeds,List.mem_append] at m
  rcases or_assoc.mp m with triple|rest
  · obtain ⟨_,_,_,g,_⟩ := report complete triple
    exact ⟨g,result triple⟩
  unfold Outcomes
  rw [support.2 s (List.mem_append.mpr rest)]
  rcases rest with pair|short
  · exact pair_pass pair
  have upper : ∃ t, s.Sublist t ∧ Good (members t) ∧ Unbounded t := by
    rcases support.1 _ short with a|⟨t,u,v⟩
    · exact ⟨powers,a,power_unbounded⟩
    exact ⟨t,v,pair_pass u⟩
  obtain ⟨t,sub,g,u⟩ := upper
  have i : members s ⊆ members t := fun _ h => sub.subset h
  exact ⟨subset_good g i,subset_many u i⟩

#print axioms complete_list
#print axioms numbers
#print axioms support
#print axioms listed
end BCert.Single.Sixteen
