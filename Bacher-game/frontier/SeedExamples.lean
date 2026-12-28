import SeedFamily
import ReplyTable

/-!
A finite application. Finite certificates use Lean's native evaluator.
The general implication shortTest is independent of this file.

Propose candidate replies with a table of sorted triples. Zero slots are
absent. The unit pile is implicit. Only the returned table of replies is
used by the proof, after checking every move with the original definitions.
-/
namespace BCert.Chain.ScaleTests
open Replies Strategy

private def cell (x a b c : ℕ) : ℕ :=
  let lo := min a b
  let hi := max a b
  let z := max hi c
  let y := min hi c
  (z*(4*x+1)+max lo y)*(x+1) + min lo y

private def hit (x : ℕ) (bits : ByteArray) (a b c : ℕ) : Bool :=
  bits[cell x a b c]! == 1

private def grid (x : ℕ) : ByteArray := Id.run do
  let mut bits := ByteArray.emptyWithCapacity ((7*x+1)*(4*x+1)*(x+1))
  for c in [0:7*x+1] do
    for b in [0:4*x+1] do
      for a in [0:x+1] do
        if c < b || b < a then
          bits := bits.push 0
        else
          let win :=
            (a > 0 && hit x bits (a-1) b c) ||
            (b > 0 && hit x bits a (b-1) c) ||
            (c > 0 && hit x bits a b (c-1)) ||
            (a > 0 && hit x bits a (b-a) c) ||
            (a > 0 && hit x bits a b (c-a)) ||
            (b > 0 && hit x bits a b (c-b))
          bits := bits.push (if win then 0 else 1)
  return bits

private def weight (x : ℕ) (t : ByteArray) (s : List ℕ) : Option ℕ := do
  let [a,b,c] := (s.reverse.tail ++ [0,0,0]).take 3 | none
  guard (hit x t a b c)
  return a*b+b*c+c*a+a+b+c

private def reply (x : ℕ) (t : ByteArray) (q : List ℕ) : List ℕ := Id.run do
  let mut best := []
  let mut limit := 100*(x+1)^2
  for r in children q do
    let c := canonical r
    if let some n := weight x t c then
      if n < limit then
        best := c
        limit := n
  return best

private def targets (a : ℕ) : List (List ℕ) :=
  let x:=3*a
  [[7*a-2,3*a,a,1],[7*x-2,3*x,x,1]] ++
    (if a%4=2 then [] else [[4*x,4*x-2,x,1]])

private def tiny (b : Table) (a : ℕ) : Bool :=
  let x:=3*a
  b.contains [7*a-2,3*a,a,1] && b.contains [7*x-2,3*x,x,1] &&
    (decide (a%4=2) || b.contains [4*x,4*x-2,x,1])

private def build (k : ℕ) : Table := Id.run do
  let x := 6*k
  let bits := grid x
  let mut b : Table := ∅
  let mut todo : List (List ℕ) := []
  for i in [2:k+1] do
    for t in targets (2*i) do
      b := b.insert t
      todo := t :: todo
  for _ in [0:bits.size] do
    match todo with
    | [] => break
    | p::ps =>
      todo := ps
      for q in children p do
        let t := reply x bits q
        if !b.contains t then
          b := b.insert t
          todo := t :: todo
  return b

private def ready (k : ℕ) (b : Table) : Bool :=
  closedTable b && (List.range' 2 (k-1)).all (fun i => tiny b (2*i))

private theorem verified : ready 24 (build 24) = true := by native_decide

/-- The scale is a multiple of six. Only its bounded index is tested.
    The other two positive parameters have no upper bounds. -/
theorem allMultipliers {k c d : ℕ} (lo : 2 ≤ k) (hi : k ≤ 24)
    (pc : 0 < c) (pd : 0 < d) :
    Good (members [8*c*d*(6*k),4*d*(6*k),d*(6*k),d]) := by
  obtain ⟨L,law⟩ := exists_game
  have check := verified
  simp only [ready,Bool.and_eq_true] at check
  have row := List.all_eq_true.mp check.2 k (List.mem_range'.mpr ⟨k-2,by omega,by omega⟩)
  change tiny (build 24) (2*k) = true at row
  simp only [tiny,Bool.and_eq_true,Bool.or_eq_true,Std.HashSet.contains_iff_mem,
    decide_eq_true_eq] at row
  rw [show 6*k=3*(2*k) by omega]
  refine shortTest law (by omega) (by omega) (correct check.1 row.1.1 L law)
    (correct check.1 row.1.2 L law) ?_ pc pd
  rcases row.2 with mod | loss
  · exact .inl mod
  right
  rw [Magnify.swap₂₃]
  exact correct check.1 loss L law

#print axioms allMultipliers
end BCert.Chain.ScaleTests
