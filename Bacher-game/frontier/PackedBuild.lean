import PackedCheck

/- Untrusted table builder, implemented in Lean so a closed numerical
   check can reconstruct a large table without including it in the source.
   No property of the builder is assumed by Packed.sound. -/
namespace BCert.Packed
namespace Build

def low (f : Read) (a : List ℕ) (w : Strip) (x : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | j+1, z =>
    let v := ((transposed f a w (j+1)).getD 0).testBit x
    low f a w x j (if v then z ||| (1 <<< (j+1)) else z)

def shifted (c : List ℕ) (z : ℕ) : ℕ :=
  c.foldl (fun t i => t ||| (z <<< i)) 0

def fill (c : List ℕ) (start free : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | k+1, z =>
    let u := start ||| (free ^^^ (free &&& shifted c z))
    if u = z then z else fill c start free k u

def extend (g : Grid) (n : ℕ) (a : List ℕ) (w : Strip) (x : ℕ) : Strip :=
  let f : Read := fun c => match c with
    | [] => some (2^(n+1)-1)
    | i::b => if b == a then w.get i else reader g n (i::b)
  let c := x::a
  let lo := low f a w x (x-1) 0
  let diag := !(children (x::c)).any (fun d => (point f n d).getD false)
  let base := if diag then lo ||| (1 <<< x) else lo
  let taken := (children c).foldl (fun t d => t ||| ((f (norm d)).getD 0)) 0
  let mask := (2^(n+1)-1) ^^^ (2^(x+1)-1)
  let free := mask ^^^ (mask &&& taken)
  let z := fill c base free (n-x+1) base
  {w with rows := w.rows.push z}

def add (n : ℕ) (g : Grid) (e : List ℕ × ℕ) : Grid :=
  let a := e.1
  let lo := a.headD 1
  let hi := min n e.2
  let init : Strip := ⟨lo,Array.replicate lo 0⟩
  g.insert a ((List.range' lo (hi+1-lo)).foldl (extend g n a) init)

def make (n : ℕ) (plan : List (List ℕ × ℕ)) : Grid := plan.foldl (add n) {}

end Build
end BCert.Packed
