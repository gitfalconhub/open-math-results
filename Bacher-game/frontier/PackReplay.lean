import Lean
import PackPulse

/-!
Adapt the replay in SecondReplay to reconstruct ordinary Lean proofs from lists of unit-propagation
hints. Each input is a projection of Rules, or a requested sign.
A learned clause is a curried proof of False given the negation
of all of its literals. The result is an ordinary dependent
lambda term. No decision by an external solver is imported.

Literal 2j represents atom j and 2j+1 represents its negation.
The three sections in the application list atoms, inputs and
deductions respectively. New clauses use only earlier indices.
-/
namespace BCert.Counterflow.Replay
open Lean Elab Tactic

private def integers (s : String) : Array Nat :=
  ((s.splitOn " ").map String.toNat!).toArray

private def atom (w : Expr) (s : String) : Expr :=
  let a := integers s
  let op := #[``Surface.E,``Surface.H,``Surface.D,``paid,``enough][a[0]!]!
  (a.extract 1 a.size).foldl (fun e x => mkApp e (mkNatLit x)) (mkApp (mkConst op) w)

private abbrev Entry := Array Nat × Expr
private def input (w r h : Expr) (s : String) : Entry :=
  let a := integers s
  let k := a[0]!
  let ops := #[``Rules.main,``Rules.next,``Rules.mixed,``Rules.shut,``Rules.wash,
    ``Rules.drift,``Rules.redE,``Rules.redD,``Rules.redH,``Rules.offE,``Rules.offD,
    ``Rules.offH,``Rules.invE,``Rules.invH,``Rules.invD,``hit_rule,``first,``lower,``other,``step]
  let n := #[4,4,4,3,3,3,3,3,3,3,3,3,4,4,4,2,2,2,2,2,0][k]! + 1
  let start := if k=20 then h else
    if k≥15 then mkApp (mkConst ops[k]!) w else mkApp2 (mkConst ops[k]!) w r
  let use := (a.extract 1 n).foldl (fun e x => mkApp e (mkNatLit x)) start
  let ok := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  (a.extract n a.size, if k=15 || k=20 then use else mkApp use ok)

private def deny (xs : Array Expr) (v : Nat) : Expr :=
  let p := xs[v/2]!
  if v%2=0 then mkNot p else p

private def bind (xs : Array Expr) (v : Nat) (body : Expr) : Expr :=
  mkLambda `u .default (deny xs v) body

private def propagate (xs : Array Expr) (db : Array Entry) (s : String) :
    Except String Entry := do
  let ns := integers s
  let n := ns[0]!
  let claim := ns.extract 1 (n+1)
  -- Values are numbered from the outside. All references below are
  -- de Bruijn indices in the corresponding local proof.
  let mut known : Std.HashMap Nat Nat := {}
  for i in [:n] do
    known := known.insert claim[i]! i
  let mut facts : Array (Expr × Expr) := #[]
  for j in ns.extract (n+1) ns.size do
    if j ≥ db.size then throw s!"invalid hint {j}"
    let (lits,entry) := db[j]!
    let depth := n+facts.size
    let reason := if entry.isBVar then mkBVar (depth+db.size-1-j) else entry
    let mut openLit : Option Nat := none
    for v in lits do
      unless known.contains v do
        if openLit.isSome then throw s!"non-unit clause {j}"
        openLit := some v
    match openLit with
    | none =>
      let proof := lits.foldl (fun e v => mkApp e (mkBVar (depth-1-known[v]!))) reason
      let result := facts.foldr (fun (t,v) e => Expr.letE `a t v e true) proof
      return (claim,claim.foldr (fun v e => bind xs v e) result)
    | some v =>
      let body := lits.foldl (fun e u => mkApp e
        (if u=v then mkBVar 0 else mkBVar (depth-known[u]!))) (reason.liftLooseBVars 0 1)
      let pr := bind xs v body
      let pr := if v%2=0 then mkApp2 (mkConst ``Classical.byContradiction)
        xs[v/2]! pr else pr
      known := known.insert (v ^^^ 1) depth
      facts := facts.push (deny xs (v ^^^ 1),pr)
  throw "the supplied hints did not end in a contradiction"

private def replay (w r h : Expr) (vars src steps : String) : Except String Expr := do
  let xs := ((vars.splitOn "\n").map (atom w)).toArray
  let mut db := ((src.splitOn "\n").map (input w r h)).toArray
  let mut learned : Array (Expr × Expr) := #[]
  for line in steps.splitOn "\n" do
    let (c,proof) ← propagate xs db line
    let t := c.foldr (fun v e => mkForall `a .default (deny xs v) e) (mkConst ``False)
    learned := learned.push (t,proof)
    db := db.push (c,mkBVar 0)
  unless db.back!.1.isEmpty do throw "missing final contradiction"
  return learned.foldr (fun (t,v) e => Expr.letE `step t v e true) (mkBVar 0)

elab "rebuild_packing " w:ident r:ident h:ident vars:str src:str steps:str : tactic => withMainContext do
  let v ← getFVarId w
  let l ← getFVarId r
  let b ← getFVarId h
  match replay (mkFVar v) (mkFVar l) (mkFVar b) vars.getString src.getString steps.getString with
  | .ok term =>
    let goal ← getMainGoal
    goal.assign term
    replaceMainGoal []
  | .error msg => throwError "{msg}"

end BCert.Counterflow.Replay
