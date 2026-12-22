import StrideProgression

/- Untrusted construction. Split long rows into pieces. The preceding
   h bits carry all the information needed for same-row moves. -/
namespace BCert.Stride.Build

def piece (c : List ℕ) (taken h : ℕ) (z k : ℕ) : ℕ :=
  let t := 1+512*k
  let base := (z >>> t) &&& (2^h-1)
  let band := (2^512-1) <<< h
  let free := band ^^^ (band &&& (taken >>> t))
  let block := Packed.Build.fill c base free 513 base
  z ||| (block <<< t)

def buildRow (b : Book) (g : Grid) (c : List ℕ) (d r h n : ℕ) : ℕ :=
  let base := (List.range (h+1)).foldl (fun z i =>
    if (peek b ((d*i+r)::core d c)).getD false then z ||| (1 <<< i) else z) 0
  let taken := (children c).foldl (fun z s => z ||| (read g (norm s)).getD 0) 0
  (List.range (n/512+1)).foldl (piece c taken h) base

def visit (b : Book) (d r h n : ℕ) : ℕ → List ℕ → Grid → Grid
  | 0, _, g => g
  | fuel+1, c, g =>
    if g.contains c then g else
    let t := (children c).foldl (fun v u => visit b d r h n fuel (norm u) v) g
    t.insert c (buildRow b t c d r h n)

def make (b : Book) (c : List ℕ) (d r h n : ℕ) : Grid :=
  visit b d r h n (c.sum+1) c {}

end BCert.Stride.Build
