import SingleTable

namespace BCert.Single.Sixteen

def pairPlans : List Plan := [
  ⟨[2,1],3,4,.more 0⟩,
  ⟨[4,1],5,8,.more 0⟩,
  ⟨[6,1],7,12,.more 0⟩,
  ⟨[8,1],9,16,.more 0⟩,
  ⟨[10,1],11,20,.more 0⟩,
  ⟨[12,1],13,24,.more 0⟩,
  ⟨[14,1],15,28,.more 0⟩,
  ⟨[16,1],17,32,.more 0⟩,
  ⟨[4,2],5,8,.more 0⟩,
  ⟨[5,2],48,20,.more 0⟩,
  ⟨[8,2],9,16,.more 0⟩,
  ⟨[9,2],48,36,.more 0⟩,
  ⟨[12,2],13,24,.more 0⟩,
  ⟨[13,2],128,52,.more 0⟩,
  ⟨[16,2],17,32,.more 0⟩,
  ⟨[4,3],5,24,.more 0⟩,
  ⟨[5,3],6,120,.more 0⟩,
  ⟨[6,3],7,12,.more 0⟩,
  ⟨[10,3],11,60,.more 0⟩,
  ⟨[11,3],12,2112,.more 0⟩,
  ⟨[12,3],13,24,.more 0⟩,
  ⟨[16,3],17,96,.more 0⟩,
  ⟨[8,4],9,16,.more 0⟩,
  ⟨[9,4],48,72,.more 0⟩,
  ⟨[10,4],48,40,.more 0⟩,
  ⟨[11,4],48,88,.more 0⟩,
  ⟨[16,4],17,32,.more 0⟩,
  ⟨[6,5],7,60,.more 0⟩,
  ⟨[9,5],10,720,.more 0⟩,
  ⟨[10,5],11,20,.more 0⟩,
  ⟨[12,5],13,120,.more 0⟩,
  ⟨[13,5],14,1040,.more 0⟩,
  ⟨[16,5],17,160,.more 0⟩,
  ⟨[8,6],9,48,.more 0⟩,
  ⟨[10,6],11,120,.more 1⟩,
  ⟨[12,6],13,24,.more 0⟩,
  ⟨[13,6],48,156,.more 0⟩,
  ⟨[15,6],48,60,.more 0⟩,
  ⟨[8,7],9,112,.more 0⟩,
  ⟨[9,7],48,1008,.more 0⟩,
  ⟨[10,7],11,140,.more 0⟩,
  ⟨[11,7],12,3080,.more 0⟩,
  ⟨[12,7],13,168,.more 11⟩,
  ⟨[13,7],14,1092,.more 0⟩,
  ⟨[14,7],15,28,.more 0⟩,
  ⟨[11,8],12,176,.more 0⟩,
  ⟨[13,8],14,208,.more 2⟩,
  ⟨[16,8],17,32,.more 0⟩,
  ⟨[10,9],11,180,.more 0⟩,
  ⟨[12,9],13,72,.more 0⟩,
  ⟨[15,9],16,180,.more 79⟩,
  ⟨[12,10],13,120,.more 0⟩,
  ⟨[12,11],13,264,.more 0⟩,
  ⟨[13,11],48,1144,.more 69⟩,
  ⟨[16,11],17,352,.more 0⟩,
  ⟨[16,12],17,96,.more 0⟩,
  ⟨[14,13],15,364,.more 0⟩,
  ⟨[16,13],17,416,.more 0⟩,
  ⟨[16,14],17,224,.more 0⟩,
  ⟨[16,15],17,160,.more 26⟩]

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pair_data : ∃ b : Book, valid b 0 = true ∧
    pairPlans.all (Plan.checked b) = true ∧
    ∀ t ∈ pairPlans, ∃ r ∈ List.range t.p, t.goal = .more r := by
  exact ⟨Build.box 16 16 0 3091,by native_decide⟩

theorem pair_pass {s : List ℕ} (m : s ∈ names pairPlans) :
    Good (members s) ∧ Unbounded s := by
  obtain ⟨b,v,checks,goals⟩ := pair_data
  obtain ⟨u,hit,rfl⟩ := List.mem_map.mp m
  have h := sound v (List.all_eq_true.mp checks u hit)
  obtain ⟨_,_,eq⟩ := goals _ hit
  rw [eq] at h
  exact h

#print axioms pair_data
#print axioms pair_pass
end BCert.Single.Sixteen
