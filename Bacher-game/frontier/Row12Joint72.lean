import Row12Sieve

/-! At most one of the four exceptional multiples of 24 can survive.
    The finite table here is constructed inside Lean and checked again
    against the multiset move list by BCert.valid. -/
namespace BCert.Row12
open Multiset

private def options24 : List ℕ := [96,120,240,264]

private def fill (b : Book) (c : List ℕ) : Book :=
  let lo := c.headD 1
  let initial : Row := ⟨lo,265,0,0,0⟩
  let row := (List.range' lo (265-lo)).foldl (fun (r : Row) n =>
    let sofar := b.insert c r
    let p := (children (n::c)).all fun child => peek sofar child == some false
    if p then {r with bits := r.bits + 2^n} else r) initial
  b.insert c row

private def square : Book :=
  let keys := [[],[1]] ++ (List.range' 1 264).map (fun k => [k,1]) ++
    (List.range' 1 264).map (fun k => [k,1,1]) ++
    (List.range' 2 263).map (fun k => [k,2,1])
  keys.foldl fill ∅

private def tests : Bool :=
  valid square 265 && options24.all fun x =>
    options24.all fun y => x == y || peek square [x,y,2,1] == some false

set_option maxHeartbeats 0 in
private theorem certified : tests = true := by native_decide

variable {L : Set Pos} {d x y n : ℕ} {S : Set ℕ}

theorem cannot_pair (law : IsPSet L) (hx : x ∈ options24) (hy : y ∈ options24)
    (ne : x≠y) : (↑[x,y,2,1] : Pos) ∉ L := by
  have h := certified
  simp only [tests,Bool.and_eq_true,List.all_eq_true] at h
  have w := h.2 x hx y hy
  simp [ne] at w
  exact fun p => Bool.noConfusion ((peek_sound law h.1 w).mp p)

private theorem above (g : Good S) (hd : 0<d) (a : 72*d∈S)
    (hit : d*n∈S) (pn : 0<n) (div : 24 ∣ n) (other : n≠72) : 72<n := by
  obtain ⟨m,rfl⟩ := div
  have e : 24*d*3 = 72*d := by ring
  have f : 24*d*m = d*(24*m) := by ring
  let U : Set ℕ := {x | 24*d*x∈S}
  have g' : Good U := pull g (show 0<24*d by omega)
  have h3 : 3∈U := by change 24*d*3∈S;rwa [e]
  have hm : m∈U := by change 24*d*m∈S;rwa [f]
  obtain ⟨L,law⟩ := exists_game
  have pair := g' L law {m,3} (by simp) (by
    intro z hz
    change z∈({m,3} : Finset ℕ) at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption)
  rw [Finset.insert_val_of_notMem (by simp;omega),Finset.singleton_val] at pair
  by_contra! small
  rcases (show m=1 ∨ m=2 by omega) with eq|eq
  · subst m
    have h := (PairWindow.scaled_pair law (by decide : 0<1) (by decide : 0<3)).mp pair
    contradiction
  subst m
  have h := (Two.pair_two law (by decide : 0<3)).mp pair
  omega

/-- In any good set containing d,2d,72d, at most one further positive
    multiple of 24d exists, even if all the other numbers are unrestricted. -/
theorem unique24 (good : Good S) (hd : 0<d) (one : d∈S) (two : 2*d∈S)
    (anchor : 72*d∈S)
    (xh : d*x∈S) (xp : 0<x) (xd : 24 ∣ x) (xn : x≠72)
    (yh : d*y∈S) (yp : 0<y) (yd : 24 ∣ y) (yn : y≠72) : x=y := by
  have hx := above good hd anchor xh xp xd xn
  have hy := above good hd anchor yh yp yd yn
  have mx : x ∈ options24 := by
    have h := twentyfour good hd one two anchor xh hx xd
    simpa [options24] using h
  have my : y ∈ options24 := by
    have h := twentyfour good hd one two anchor yh hy yd
    simpa [options24] using h
  by_contra ne
  have g : Good (members [x,y,2,1]) := by
    intro L law U hU inc
    apply pull good hd L law U hU
    intro z hz
    change d*z∈S
    have m := inc hz
    simp [members] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact xh
    · exact yh
    · rwa [Nat.mul_comm]
    simpa using one
  obtain ⟨L,law⟩ := exists_game
  exact cannot_pair law mx my ne (needed (t:=[x,y,2,1]) g (by simp;omega)
    (List.Sublist.refl _) (by simp) L law)

#print axioms cannot_pair
#print axioms unique24
end BCert.Row12
