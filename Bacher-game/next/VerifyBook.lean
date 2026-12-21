import WordMoves
import Std.Data.HashMap.Lemmas
import Mathlib.Data.List.Sublists

namespace BCert
open Multiset

structure Row where
  lo : ℕ
  stop : ℕ
  period : ℕ
  stride : ℕ
  bits : ℕ
abbrev Book := Std.HashMap (List ℕ) Row

def Row.bit (r : Row) (x : ℕ) : Bool :=
  r.bits.testBit (if x < r.stop then x else r.stop + (x-r.stop)%r.period)

def readAt (b : Book) (c : List ℕ) (x : ℕ) : Option Bool :=
  match b[c]? with
  | none => none
  | some r => if r.lo ≤ x ∧ (x < r.stop ∨ 0 < r.period) then some (r.bit x) else none

def norm (c : List ℕ) := c.mergeSort (fun x y => decide (y ≤ x))
theorem norm_ok (c : List ℕ) : (↑(norm c) : Pos) = ↑c :=
  coe_eq_coe.mpr (List.mergeSort_perm _ _)

def peek (b : Book) (s : List ℕ) : Option Bool :=
  match norm s with
  | [] => none
  | x::c => readAt b c x

def verifies {α : Type} (v : Bool) (l : List α) (f : α → Option Bool) : Bool :=
  if v then l.all (fun z => f z == some false)
  else l.any (fun z => f z == some true)

def below (b : Book) (c : List ℕ) (r : Row) (x : ℕ) :=
  verifies (r.bit x) (children (x::c)) (peek b)

-- Every large-pile child is described by a core and a subtraction offset.
abbrev Edge := List ℕ × ℕ
def edges (c : List ℕ) : List Edge :=
  (children c).map (fun t => (norm t,0)) ++ c.map (fun a => (c,a))
def target (x : ℕ) (e : Edge) : Pos := ↑((x-e.2)::e.1)
def sample (b : Book) (x : ℕ) (e : Edge) := readAt b e.1 (x-e.2)
def ready (b : Book) (B k : ℕ) (e : Edge) : Bool :=
  match b[e.1]? with
  | none => false
  | some r => decide (r.stop + e.2 ≤ B ∧ r.lo + e.2 ≤ B ∧ 0 < r.period ∧ r.period ∣ k)

def top (b : Book) (c : List ℕ) (r : Row) (B : ℕ) : Bool :=
  decide (0 < r.stride ∧ r.stop ≤ B ∧ r.period ∣ r.stride) &&
  (c.all fun z => decide (z < B)) &&
  ((edges c).all (ready b B r.stride)) &&
  ((List.range' B r.stride).all fun x => verifies (r.bit x) (edges c) (sample b x))

def checkRow (b : Book) (B : ℕ) (c : List ℕ) (r : Row) : Bool :=
  decide (0 < r.lo) && (c.all fun z => decide (0 < z)) &&
  ((List.range' r.lo ((if r.period = 0 then r.stop else B) - r.lo)).all (below b c r)) &&
  (if r.period = 0 then true else top b c r B)
def valid (b : Book) (B : ℕ) := b.toList.all (fun p => checkRow b B p.1 p.2)

theorem memRange {x a b : ℕ} (h : a ≤ x) (k : x < a+b) : x ∈ List.range' a b := by
  exact List.mem_range'.mpr ⟨x-a,by omega,by simp; omega⟩

theorem shiftBit (r : Row) {x k : ℕ} (h : r.stop ≤ x) (d : r.period ∣ k) :
    r.bit (x+k) = r.bit x := by
  unfold Row.bit
  rw [if_neg (by omega), if_neg (by omega), show x+k-r.stop=x-r.stop+k by omega]
  obtain ⟨z,rfl⟩ := d
  rw [Nat.add_mul_mod_self_left]

theorem shiftSample {b : Book} {B k x : ℕ} {e : Edge}
    (readyE : ready b B k e = true) (hx : B ≤ x) :
    sample b (x+k) e = sample b x e := by
  unfold ready at readyE
  unfold sample readAt
  cases h : b[e.1]? with
  | none => simp [h] at readyE
  | some r =>
    simp [h] at readyE
    obtain ⟨a,c,d,g⟩ := readyE
    simp only [show x+k-e.2=x-e.2+k by omega]
    simp [show r.lo ≤ x-e.2+k by omega,show r.lo ≤ x-e.2 by omega,d,shiftBit r (x:=x-e.2) (by omega) g]

theorem topAll {b : Book} {B : ℕ} {c : List ℕ} {r : Row}
    (ht : top b c r B = true) (x : ℕ) (hx : B ≤ x) :
    verifies (r.bit x) (edges c) (sample b x) = true := by
  simp only [top,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  obtain ⟨⟨⟨⟨pk,ls,dv⟩,_⟩,rdy⟩,seed⟩ := ht
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases lt : x < B+r.stride
    · exact seed x (memRange hx lt)
    let y := x-r.stride
    have hy : B ≤ y := by dsimp [y]; omega
    have e : y+r.stride=x := by dsimp [y]; omega
    have old := ih y (by omega) hy
    rw [← e,shiftBit r (by omega) dv]
    simp only [verifies] at old ⊢
    cases hh : r.bit y <;> simp only [hh, Bool.false_eq_true, if_false, if_true] at old ⊢
    case true =>
      rw [List.all_eq_true] at old ⊢
      intro z hz
      rw [shiftSample (rdy z hz) hy]
      exact old z hz
    case false =>
      rw [List.any_eq_true] at old ⊢
      obtain ⟨z,hz,corr⟩ := old
      exact ⟨z,hz,by rw [shiftSample (rdy z hz) hy];exact corr⟩

theorem edge_iff (x : ℕ) (c : List ℕ) (hc : ∀ a ∈ c, 0 < a)
    (big : ∀ a ∈ c, a < x) (hx : 0 < x) (t : Pos) :
    Move (↑(x::c)) t ↔ ∃ e ∈ edges c, target x e = t := by
  rw [large_moves x c hc big hx t]
  simp only [edges,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨q,m,eq⟩|⟨a,m,eq⟩)
    · exact ⟨(norm q,0),Or.inl ⟨q,m,rfl⟩,by change (x ::ₘ (↑(norm q) : Pos)) = t; rw [norm_ok]; exact eq⟩
    · exact ⟨(c,a),Or.inr ⟨a,m,rfl⟩,eq⟩
  · rintro ⟨e,(⟨q,m,rfl⟩|⟨a,m,rfl⟩),eq⟩
    · exact Or.inl ⟨q,m,by change (x ::ₘ (↑(norm q) : Pos)) = t at eq; rw [norm_ok] at eq; exact eq⟩
    · exact Or.inr ⟨a,m,eq⟩

theorem step {L : Set Pos} (law : IsPSet L) {s : Pos} {v : Bool}
    {α : Type} (l : List α) (t : α → Pos) (f : α → Option Bool)
    (moves : ∀ q, Move s q ↔ ∃ a ∈ l, t a = q)
    (ok : verifies v l f = true)
    (ih : ∀ a ∈ l, ∀ u, f a = some u → (t a ∈ L ↔ u=true)) :
    s ∈ L ↔ v=true := by
  cases v with
  | true =>
    simp [verifies,List.all_eq_true] at ok
    refine iff_of_true ((law s).mpr ?_) rfl
    intro q m
    obtain ⟨a,ha,rfl⟩ := (moves q).mp m
    exact fun h => Bool.noConfusion ((ih a ha false (ok a ha)).mp h)
  | false =>
    simp [verifies,List.any_eq_true] at ok
    obtain ⟨a,ha,eq⟩ := ok
    exact iff_of_false (fun hs => (law s).mp hs _ ((moves _).mpr ⟨a,ha,rfl⟩)
      ((ih a ha true eq).mpr rfl)) (by decide)

theorem sound {L : Set Pos} (law : IsPSet L) {b : Book} {B : ℕ} (hb : valid b B = true)
    (s : Pos) :
    ∀ (x : ℕ) (c : List ℕ) (v : Bool), (↑(x::c) : Pos) = s →
      readAt b c x = some v → (s ∈ L ↔ v=true) := by
  induction s using WellFounded.induction (measure (fun p : Pos => p.sum)).wf with
  | h s ih =>
    rintro x c v rfl hd
    unfold readAt at hd
    cases hrow : b[c]? with
    | none => simp [hrow] at hd
    | some r =>
      rw [hrow] at hd
      change (if r.lo ≤ x ∧ (x < r.stop ∨ 0 < r.period) then some (r.bit x) else none) = some v at hd
      have hr := List.all_eq_true.mp hb (c,r) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hrow)
      change checkRow b B c r = true at hr
      simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hr
      obtain ⟨⟨⟨l,hc⟩,fin⟩,inf⟩ := hr
      split at hd
      · rename_i ok
        have hx : 0 < x := by omega
        have eq : r.bit x = v := by simpa using hd
        subst v
        by_cases low : x < (if r.period = 0 then r.stop else B)
        · have pos : ∀ z ∈ x::c, 0 < z := by simpa using And.intro hx hc
          apply step law (children (x::c)) (fun q => (↑q : Pos)) (peek b)
            (move_iff _ pos) (fin x (memRange ok.1 (by omega)))
          intro q hq u hu
          have hm := (move_iff _ pos (↑q)).mpr ⟨q,hq,rfl⟩
          unfold peek at hu
          cases hq' : norm q with
          | nil => simp [hq'] at hu
          | cons z zs =>
            rw [hq'] at hu
            exact ih _ (decreases hm) z zs u (by rw [← hq', norm_ok]) hu
        · have per : r.period ≠ 0 := by
            intro he
            rw [if_pos he] at low
            omega
          rw [if_neg per] at low inf
          have big : ∀ z ∈ c, z < x := by
            have H := inf
            simp only [top,Bool.and_eq_true] at H
            have hbig := H.1.1.2
            intro z hz
            have := of_decide_eq_true (List.all_eq_true.mp hbig z hz)
            omega
          have moves := edge_iff x c hc big hx
          apply step law (edges c) (target x) (sample b x) moves (topAll inf x (by omega))
          intro e he u hu
          have hm := (moves _).mpr ⟨e,he,rfl⟩
          exact ih _ (decreases hm) _ _ u rfl hu
      · contradiction

theorem peek_sound {L : Set Pos} (law : IsPSet L) {b : Book} {B : ℕ} (hb : valid b B = true)
    {s : List ℕ} {u : Bool} (ok : peek b s = some u) :
    (↑s : Pos) ∈ L ↔ u = true := by
  unfold peek at ok
  cases eq : norm s with
  | nil => simp [eq] at ok
  | cons x c =>
    rw [eq] at ok
    exact sound law hb _ x c u (by rw [← eq,norm_ok]) ok

#print axioms sound
end BCert
