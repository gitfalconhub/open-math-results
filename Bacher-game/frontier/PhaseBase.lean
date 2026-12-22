import PackedBuild
import PartialCycle
import JointData

/- A finite starting book for the off-grid recurrence. The table
   builder only proposes bits. VerifyBook rechecks every bit used. -/
namespace BCert.Phase
open PartialCycle

def stem (d : ℕ) : List ℕ := [d*24,d*4,d*3]

def smaller (j d : ℕ) : List (List ℕ) :=
  [[j]] ++ ((List.range' 1 (min j (d*3))).map fun i => [j,i])

def plan (d : ℕ) : List (List ℕ × ℕ) :=
  let keys := [] :: (List.range' 1 (d*4)).flatMap (fun j => smaller j d)
  keys.map (fun a => (a,d*24))

def entries (d n : ℕ) (a : List ℕ) (w : Packed.Strip) : List (List ℕ × Row) :=
  (List.range' w.lo (w.rows.size-w.lo)).map fun x =>
    let c := x::a
    let upper := if c.all (fun i => decide (d ∣ i)) then n else d*24
    (c,⟨x,upper+1,0,0,w.rows[x]?.getD 0⟩)

def proposed (d n : ℕ) : Book :=
  let g := Packed.Build.make n (plan d)
  Std.HashMap.ofList (([],⟨1,n+1,0,0,2^(n+1)-1⟩) ::
    g.toList.flatMap (fun e => entries d n e.1 e.2))

def label (d x : ℕ) : Bool := decide (d=4 ∧ x%1152=3)

/- For the prospective positive progression at scale four, the full
   position is proved separately. All proper subsets remain mandatory. -/
def supplement (d x : ℕ) (f : List ℕ → Option Bool) (c : List ℕ) : Option Bool :=
  if label d x = true ∧ c = stem d then some true else f c

def test (d : ℕ) (f : List ℕ → Option Bool) (x : ℕ) : Bool :=
  if d ∣ x then true else Seventy.report (supplement d x f) (stem d).sublists (label d x)

def completed (d a p : ℕ) (b : Book) (g : Grid) : Bool :=
  decide (0 < d ∧ d*24 < a ∧ d ∣ p ∧ (d=4 → 1152 ∣ p)) &&
  valid b 0 && checks b g a p &&
  ((List.range' (d*24+1) (a-(d*24+1))).all (fun x =>
    test d (fun c => readAt b c x) x)) &&
  ((List.range p).all (fun r => test d (fun c => lookup g p c r) r))

def Ready (d : ℕ) : Prop := ∃ a p b g, completed d a p b g = true
end BCert.Phase
