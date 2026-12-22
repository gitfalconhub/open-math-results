import PackedBuild
import PartialCycle

/- Untrusted calculation for small starting sets. Every table returned
   here must separately pass the move checks in VerifyBook and PartialCycle. -/
namespace BCert.Single.Build
open PartialCycle

def plan (h j i : ℕ) : List (List ℕ × ℕ) :=
  let tail := (List.range' 1 j).flatMap fun a =>
    [[a]] ++ (List.range' 1 (min i a)).map (fun b => [a,b])
  ([]::tail).map (fun s => (s,h))

def rows (n : ℕ) (s : List ℕ) (w : Packed.Strip) : List (List ℕ × Row) :=
  (List.range' w.lo (w.rows.size-w.lo)).map fun x =>
    (x::s,⟨x,n+1,0,0,w.rows[x]?.getD 0⟩)

def box (h j i n : ℕ) : Book :=
  let g := Packed.Build.make n (plan h j i)
  Std.HashMap.ofList (([],⟨1,n+1,0,0,2^(n+1)-1⟩) ::
    g.toList.flatMap (fun e => rows n e.1 e.2))

def rotate (p mask j z : ℕ) : ℕ := ((z <<< j) &&& mask) ||| (z >>> (p-j))

def trim (c : List ℕ) (p mask : ℕ) (kids : Marks) : ℕ → Marks → Marks
  | 0,z => z
  | t+1,z =>
    let support := c.foldl (fun w j =>
      (⟨w.yes ||| rotate p mask j z.yes, w.no &&& rotate p mask j z.no⟩ : Marks)) kids
    let a := z.yes &&& support.no
    let b := z.no &&& support.yes
    if a == z.yes && b == z.no then z else trim c p mask kids t ⟨a,b⟩

def makeMarks (b : Book) (a p : ℕ) (g : Grid) (c : List ℕ) : Marks :=
  let mask := 2^p-1
  let bits := (List.range' a p).foldl (fun z i =>
    if (readAt b c i).getD false then z ||| (1 <<< (i%p)) else z) 0
  let kids := (children c).foldl (fun w t =>
    let v := g[norm t]?.getD ⟨0,0⟩
    (⟨w.yes ||| v.yes, w.no &&& v.no⟩ : Marks)) (⟨0,mask⟩ : Marks)
  trim c p mask kids (2*p+1) ⟨bits,mask ^^^ bits⟩

def visit (b : Book) (a p : ℕ) : ℕ → List ℕ → Grid → Grid
  | 0,_,g => g
  | fuel+1,c,g =>
    if g.contains c then g else
    let t := (children c).foldl (fun v u => visit b a p fuel (norm u) v) g
    t.insert c (makeMarks b a p t c)

def mark (b : Book) (s : List ℕ) (a p : ℕ) : Grid :=
  s.sublists.foldl (fun g c => visit b a p (c.sum+1) c g) {}

end BCert.Single.Build
