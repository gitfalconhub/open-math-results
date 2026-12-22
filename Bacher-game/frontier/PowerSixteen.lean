import SingleTable

/- The five powers of two through 16. Yuanhongde Wang gives a fuller
   list of eventual residues in the answer to MathOverflow 401753.
   We need one progression for this seed and its subsets. -/
namespace BCert.Single.Sixteen

def powers : List ℕ := [16,8,4,2,1]

def tails : List ℕ → ℕ → List (List ℕ)
  | [],_ => [[]]
  | i::is,h => [] :: (List.range' 1 (min i h)).flatMap
      (fun x => (tails is x).map (x :: ·))

def powerBook : Book :=
  let plan := (tails [8,4,2,1] 16).map (fun s => (s,16))
  let g := Packed.Build.make 3407 plan
  Std.HashMap.ofList (([],⟨1,3408,0,0,2^3408-1⟩) ::
    g.toList.flatMap (fun e => Build.rows 3407 e.1 e.2))

set_option maxHeartbeats 0

theorem power_data : ∃ b : Book, valid b 0 = true ∧
    Plan.checked b ⟨powers,48,3360,.more 960⟩ = true := by
  exact ⟨powerBook,by native_decide⟩

theorem power_unbounded : Good (members powers) ∧ Unbounded powers := by
  obtain ⟨b,v,q⟩ := power_data
  exact sound v q

#print axioms power_data
#print axioms power_unbounded
end BCert.Single.Sixteen
