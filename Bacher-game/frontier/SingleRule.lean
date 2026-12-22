import SingleBook

/- A negative tail plus the exact early answers gives a finite list.
   A single positive residue class suffices for infinitely many additions. -/
namespace BCert.Single
open PartialCycle

inductive Claim
  | last (xs : List ℕ)
  | more (residue : ℕ)
  deriving Repr, DecidableEq

def Claim.means (s : List ℕ) : Claim → Prop
  | .last xs => ExactList s xs
  | .more _ => Unbounded s

def early (b : Book) (s xs : List ℕ) (n : ℕ) : Bool :=
  if n ∈ s then true else test b (n::s) (decide (n ∈ xs))

def outcome (b : Book) (g : Grid) (s : List ℕ) (a p : ℕ) : Claim → Bool
  | .last xs =>
    (xs.all fun n => decide (0 < n ∧ n < a ∧ n ∉ s)) &&
    ((List.range' 1 (a-1)).all (early b s xs)) &&
    ((List.range p).all fun r =>
      s.sublists.any fun c => lookup g p c r == some false)
  | .more r => decide (r < p) && (s.sublists.all fun c => lookup g p c r == some true)

def validates (b : Book) (g : Grid) (s : List ℕ) (a p : ℕ) (c : Claim) : Bool :=
  decide s.Nodup && test b s true &&
  (s.all fun n => decide (0 < n ∧ n < a)) &&
  checks b g a p && outcome b g s a p c

variable {b : Book} {g : Grid} {s : List ℕ} {a p B n : ℕ} {v : Bool} {L : Set Pos}

private theorem from_residue (law : IsPSet L) (hb : valid b B = true)
    (ok : checks b g a p = true) (ge : a ≤ n) (c : List ℕ)
    (z : lookup g p c (n%p) = some v) :
    (↑(n::c) : Pos) ∈ L ↔ v=true := by
  apply PartialCycle.sound law hb ok _ n c v rfl ge
  simpa only [lookup,value,Nat.mod_mod] using z

theorem sound {c : Claim} (hb : valid b B = true)
    (ok : validates b g s a p c = true) : Good (members s) ∧ c.means s := by
  simp only [validates,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨nd,base⟩,lower⟩,cycle⟩,result⟩ := ok
  have good := (correct hb nd base).mpr rfl
  have size := cycle
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at size
  have ap := size.1.1
  have pp := size.1.2
  obtain ⟨L,law⟩ := exists_game
  have skip (x : ℕ) (hi : a ≤ x) : x ∉ s :=
    fun hx => (lower x hx).2.not_ge hi
  refine ⟨good,?_⟩
  cases c with
  | last xs =>
    simp only [outcome,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq,
      decide_eq_true_eq] at result
    obtain ⟨⟨fresh,first⟩,tail⟩ := result
    have small (x : ℕ) (px : 0 < x) (lo : x < a) (ext : x ∉ s) :
        Good (members (x::s)) ↔ x ∈ xs := by
      have chk := first x (memRange px (by omega))
      rw [early,if_neg ext] at chk
      rw [correct hb (List.nodup_cons.mpr ⟨ext,nd⟩) chk,decide_eq_true_eq]
    intro x
    constructor
    · rintro ⟨px,free,works⟩
      by_cases lo : x < a
      · exact (small x px lo free).mp works
      obtain ⟨r,m,z⟩ := tail (x%p) (List.mem_range.mpr (Nat.mod_lt _ pp))
      have bad := from_residue law hb cycle (by omega : a ≤ x) r z
      have accepted := ((extension_tests law s nd free).mp works).2 r m
      exact (Bool.noConfusion (bad.mp accepted))
    intro m
    obtain ⟨px,lo,out⟩ := fresh _ m
    exact ⟨px,out,(small _ px lo out).mpr m⟩
  | more r =>
    simp only [outcome,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at result
    intro N
    let x := r + p*(N+a)
    have h : N+a ≤ p*(N+a) := by simpa using Nat.mul_le_mul_right (N+a) pp
    have hi : a ≤ x := by unfold x; omega
    have mod : x%p=r := by unfold x; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt result.1]
    refine ⟨x,by unfold x;omega,by omega,skip _ hi,?_⟩
    refine (extension_tests law s nd (skip _ hi)).mpr ⟨good,?_⟩
    intro t ht
    exact (from_residue law hb cycle hi t (v:=true) (by rw [mod];exact result.2 t ht)).mpr rfl

#print axioms sound
end BCert.Single
