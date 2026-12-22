import PackedBits

/- Each key a names an array of cores x::a. A row covers all columns
   1 through n, even those below x. A small column y is checked against
   the transposed entry in column x. -/
namespace BCert.Packed
open Multiset

structure Strip where
  lo : ℕ
  rows : Array ℕ
abbrev Grid := Std.HashMap (List ℕ) Strip

@[inline] def Strip.get (s : Strip) (x : ℕ) : Option ℕ :=
  if s.lo ≤ x then s.rows[x]? else none

def reader (g : Grid) (n : ℕ) : Read
  | [] => some (2^(n+1)-1)
  | x::a => g[a]?.bind fun w => w.get x

def point (f : Read) (n : ℕ) (s : List ℕ) : Option Bool :=
  match norm s with
  | [] => none
  | y::c => if 0 < y ∧ y ≤ n then (f c).map fun r => r.testBit y else none

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | j+1 => if f (j+1) then scan f j else false

theorem scan_ok {f : ℕ → Bool} {m j : ℕ} (h : scan f m = true) (p : 0 < j) (q : j ≤ m) :
    f j = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [scan] at h
    split at h
    · by_cases e : j=m+1
      · subst j;assumption
      exact ih h (by omega)
    contradiction

@[inline] def transposed (f : Read) (a : List ℕ) (w : Strip) (y : ℕ) : Option ℕ :=
  if w.lo ≤ y then w.rows[y]? else f (norm (y::a))

def rowOK (f : Read) (a : List ℕ) (w : Strip) (x n z : ℕ) : Bool :=
  decide (0 < x ∧ x ≤ n) &&
  (a.all fun i => decide (0 < i ∧ i ≤ x)) &&
  (scan (fun y =>
    match transposed f a w y with
    | none => false
    | some r => z.testBit y == r.testBit x) (x-1)) &&
  verifies (z.testBit x) (children (x::x::a)) (point f n) &&
  high f (x::a) x n z

def stripOK (g : Grid) (n : ℕ) (a : List ℕ) (w : Strip) : Bool :=
  (List.range' w.lo (w.rows.size - w.lo)).all fun x =>
    match w.rows[x]? with
    | some z => rowOK (reader g n) a w x n z
    | none => false

def validGrid (g : Grid) (n : ℕ) : Bool :=
  g.toList.all fun p => stripOK g n p.1 p.2

variable {g : Grid} {n x y z : ℕ} {a : List ℕ} {w : Strip}

theorem extract (ok : validGrid g n = true)
    (h : reader g n (x::a) = some z) :
    ∃ w, g[a]? = some w ∧ rowOK (reader g n) a w x n z = true := by
  rw [reader] at h
  cases e : g[a]? with
  | none => simp [e] at h
  | some w =>
    simp only [e,Option.bind_some,Strip.get] at h
    split at h
    · rename_i hle
      have hx := (Array.getElem?_eq_some_iff.mp h).choose
      have v := List.all_eq_true.mp ok (a,w) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e)
      change stripOK g n a w = true at v
      unfold stripOK at v
      have k := List.all_eq_true.mp v x (memRange hle (by omega))
      exact ⟨w,rfl,by simpa only [h] using k⟩
    contradiction

theorem transpose (hr : rowOK (reader g n) a w x n z = true)
    (h : g[a]? = some w) (py : 0 < y) (lt : y < x) :
    ∃ b : List ℕ, (↑(y::x::a) : Pos) = ↑(x::b) ∧ (∀ i ∈ b, i ≤ x) ∧
      ∃ r, reader g n b = some r ∧ z.testBit y = r.testBit x := by
  simp only [rowOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hr
  have low := scan_ok hr.1.1.2 py (by omega)
  have small : ∀ i ∈ y::a, i ≤ x := by
    intro i m
    rcases List.mem_cons.mp m with rfl|k
    · exact lt.le
    exact (hr.1.1.1.2 i k).2
  have eq : (↑(y::x::a) : Pos) = ↑(x::y::a) := cons_swap y x (↑a : Pos)
  cases e : transposed (reader g n) a w y with
  | none => simp [e] at low
  | some r =>
    simp only [e,beq_iff_eq] at low
    unfold transposed at e
    split at e
    · rename_i le
      refine ⟨y::a,eq,small,r,?_,low⟩
      simp only [reader,h,Option.bind_some,Strip.get,if_pos le,e]
    · refine ⟨norm (y::a),?_,?_,r,e,low⟩
      · rw [eq]
        change x ::ₘ (↑(y::a) : Pos) = x ::ₘ (↑(norm (y::a)) : Pos)
        rw [norm_ok]
      intro i hi
      exact small i ((List.mergeSort_perm _ _).mem_iff.mp hi)
#print axioms extract
#print axioms transpose
end BCert.Packed
