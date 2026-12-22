import PatternData
import PatternLink
import SixteenFamily

/- The generator supplies only candidates. Check the entire game recurrence,
   both edges of the stored window, every addition and the two minimality
   conditions for each of the 117 rows. -/
namespace BCert.Single.Sixteen

def initialBook : Book :=
  let plan := (tails [16,16,2,1] 16).map (fun s => (s,16))
  let g := Packed.Build.make 17 plan
  Std.HashMap.ofList (([],⟨1,18,0,0,2^18-1⟩) ::
    g.toList.flatMap (fun e => Build.rows 17 e.1 e.2))

def gridFor (b : Book) (e : Pattern) : Stride.Grid :=
  e.seed.sublists.foldl
    (fun g c => Stride.Build.visit b 1 1 16 (e.first+e.width) (c.sum+1) c g) {}

def entryOK (b : Book) (e : Pattern) : Bool :=
  decide (e.seed ∈ seeds) && e.sharp &&
    Pattern.conforms b (gridFor b e) 16 e

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem all_rows :
    (patterns.map Pattern.seed).Nodup ∧ patterns.length=117 ∧
    (∀ s ∈ seeds, s ∈ patterns.map Pattern.seed) ∧
    (∀ e ∈ patterns, e.start ≤ 609 ∧ e.period ≤ 6720) ∧
    (∀ e ∈ patterns, e.start=609 ↔ e.seed=powers) ∧
    (∀ e ∈ patterns, e.period=6720 ↔ e.seed=powers ∨ e.seed=[16,8,4,1]) := by
  native_decide

theorem table : ∃ b, valid b 0 = true ∧
    patterns.all (entryOK b) = true := by
  exact ⟨initialBook,by native_decide⟩

#print axioms all_rows
#print axioms table
end BCert.Single.Sixteen
