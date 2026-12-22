import SingleTable

/- Each line gives a descending seed, a threshold, a period and
   either the complete finite list or one successful residue.
   All omitted triples are checked against the multiset game. -/
namespace BCert.Single.Sixteen

def plans : List Plan := [
  ⟨[16,14,1],17,224,.more 132⟩,
  ⟨[16,13,8],120,32,.last []⟩,
  ⟨[16,12,5],193,96,.last [160,192]⟩,
  ⟨[16,12,3],120,32,.last [64,96]⟩,
  ⟨[16,12,2],17,96,.last []⟩,
  ⟨[16,12,1],64,32,.last []⟩,
  ⟨[16,11,8],120,96,.last []⟩,
  ⟨[16,11,3],120,96,.last []⟩,
  ⟨[16,8,4],17,32,.more 0⟩,
  ⟨[16,8,2],17,32,.more 0⟩,
  ⟨[16,8,1],17,32,.more 0⟩,
  ⟨[16,5,3],40,480,.more 0⟩,
  ⟨[16,5,2],17,480,.more 0⟩,
  ⟨[16,4,3],17,96,.more 0⟩,
  ⟨[16,4,2],17,32,.more 8⟩,
  ⟨[16,4,1],17,32,.more 2⟩,
  ⟨[16,2,1],17,96,.more 0⟩,
  ⟨[13,5,2],64,3120,.more 52⟩,
  ⟨[12,10,1],13,240,.more 0⟩,
  ⟨[12,6,5],13,120,.more 0⟩,
  ⟨[12,6,3],13,24,.more 0⟩,
  ⟨[12,6,1],13,24,.more 0⟩,
  ⟨[12,2,1],13,48,.more 0⟩,
  ⟨[10,9,4],64,720,.more 184⟩,
  ⟨[10,6,1],11,240,.more 0⟩,
  ⟨[10,5,3],40,16,.last []⟩,
  ⟨[10,4,1],40,40,.more 24⟩,
  ⟨[9,5,2],40,24,.last []⟩,
  ⟨[9,4,2],64,72,.more 0⟩,
  ⟨[8,6,1],9,16,.last []⟩,
  ⟨[8,4,2],9,16,.more 0⟩,
  ⟨[8,4,1],9,16,.more 0⟩,
  ⟨[8,2,1],9,16,.more 4⟩,
  ⟨[4,2,1],5,8,.more 0⟩]

def closed : List (List ℕ) := [[16,13,8],[16,12,2],[16,12,1],[16,11,8],[16,11,3],[10,5,3],[9,5,2],[8,6,1]]

def s3 : List ℕ := [16,12,3]
def s5 : List ℕ := [16,12,5]

def kind (s : List ℕ) : Option (List ℕ) :=
  if s ∈ closed then some [] else if s=s3 then some [64,96]
  else if s=s5 then some [160,192] else none

def ClaimData (z : Claim) : Option (List ℕ) :=
  match z with
  | .last xs => some xs
  | .more _ => none

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem complete : Census 16 plans := by
  exact ⟨Build.box 16 16 16 3183,by native_decide⟩

theorem counts : plans.length=34 ∧ (names plans).Nodup ∧
    closed.length=8 ∧ closed.Nodup ∧
    (plans.filter fun u => (ClaimData u.goal).isNone).length=24 ∧
    (plans.filter fun u => decide (ClaimData u.goal = some [])).length=8 ∧
    (plans.filter fun u => decide (u.s=s3 ∨ u.s=s5)).length=2 ∧
    (∀ u ∈ plans, ClaimData u.goal=kind u.s ∧
      ∃ a ∈ List.range 17, ∃ b ∈ List.range 17, ∃ c ∈ List.range 17,
        u.s=[c,b,a] ∧ 0<a ∧ a<b ∧ b<c ∧ c≤16) := by
  native_decide

#print axioms complete
#print axioms counts
end BCert.Single.Sixteen
