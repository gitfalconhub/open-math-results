import LocalWindow
import SingleBuild

/- Untrusted row constructor. Generate a long row by recursively joining
   chunks. Only the last h bits of an earlier chunk affect the next. -/
namespace BCert.LocalWindow
namespace Build

structure Hint where
  big : ℕ
  small : ℕ
  cutoff : ℕ
  period : ℕ
  stride : ℕ
  witness : ℕ
  deriving Repr

def entry (h : Hint) : List ℕ := [h.big,h.small]

def segment (c : List ℕ) (h : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, z, taken =>
    let band := (2^512-1) <<< (h+1)
    let free := band ^^^ (band &&& (taken <<< (h+1)))
    Packed.Build.fill c z free 513 z
  | k+1, z, taken =>
    let width := 512 * 2^k
    let left := segment c h k z (taken &&& (2^width-1))
    let right := segment c h k (left >>> width) (taken >>> width)
    left ||| (right <<< width)

def add (old : Book) (h : ℕ) (b : Book) (c : List ℕ) (a p q : ℕ) : Book :=
  let n := a+h+q
  let z := (List.range' 1 h).foldl (fun v x =>
    if (peek old (x::c)).getD false then v ||| (1 <<< x) else v) 0
  let taken := (children c).foldl (fun v t =>
    v ||| ((b[norm t]?).map (fun r => fill r n)).getD 0) 0
  let all := segment c h (Nat.log2 (n/512+1)+1) z (taken >>> (h+1))
  b.insert c ⟨1,a,p,q,all &&& (2^(a+p)-1)⟩

def base (old : Book) (h : ℕ) : Book :=
  let init := add old h {} [] 1 1 1
  (List.range' 1 h).foldl (fun b i => add old h b [i] 1 (2*i) (2*i)) init

def addHints (old : Book) (h : ℕ) (b : Book) (plans : List Hint) : Book :=
  plans.foldl (fun u z => add old h u (entry z) z.cutoff z.period z.stride) b

def make (old : Book) (h : ℕ) (plans : List Hint) : Book :=
  addHints old h (base old h) plans

end Build
end BCert.LocalWindow
