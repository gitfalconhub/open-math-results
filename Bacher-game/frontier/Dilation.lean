import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.BigOperators.Group.List
import UniformStep

/- Uniformity across all dilations and all residues of a new pile. The
   bounds depend only on the unscaled width and total of the starting core.
   See the fixed-core analyses by Toolbloxindex and Wang (MO 401753) and
   Ho2ru's residue splitting for triples (Left to Solve note 2625740). -/
namespace BCert.Uniform
open Multiset

variable {L : Set Pos} {B h d n x : ℕ} {s : List ℕ}

/-- One common threshold and period for all normalized rows of bounded
    height and width, for every scale and every nonnegative offset. -/
theorem row (law : IsPSet L) (hd : 0<d) (r : ℕ)
    (hs : Narrow B s) (height : (↑s : Pos).sum ≤ h) (hn : onset B h ≤ n) :
    bit L s d r (n+cycle B h) ↔ bit L s d r n := by
  induction h generalizing s n with
  | zero =>
    have empty : s=[] := by
      cases s with
      | nil => rfl
      | cons b s =>
        have pos := (hs b (by simp)).1
        change (b ::ₘ (↑s : Pos)).sum ≤ 0 at height
        rw [sum_cons] at height
        omega
    subst s
    have yes (m : ℕ) : bit L [] d r m := by
      change (↑[d*m+r] : Pos) ∈ L
      rw [law]
      intro t move
      obtain ⟨a,b,ab,_,_,_⟩ := move
      have q := card_le_card ab
      simp at q
    exact iff_of_true (yes _) (yes _)
  | succ h ih =>
    let G := fun m => ∀ q ∈ children s, ¬ bit L q d r m
    have clock (m : ℕ) (hm : onset B h ≤ m) : G (m+cycle B h) ↔ G m := by
      refine forall_congr' fun q => forall_congr' fun hq => ?_
      obtain ⟨nq,lt⟩ := lower hs hq
      exact not_congr (ih nq (by omega) hm)
    have eq : cycle B (h+1)=cycle B h * scale B := pow_succ _ _
    rw [eq]
    exact memory (P:=bit L s d r) s (pos_onset _ _) hs
      (fun _ hi => equation law hs hd r hi) clock n hn

private theorem translated {r : ℕ} (hd : 0<d)
    (hs : Narrow B s) (height : (↑s : Pos).sum ≤ h)
    (nd : s.Nodup) (large : B<n) (hn : onset B h ≤ n) :
    Good (members ((d*(n+cycle B h)+r)::times d s)) ↔
    Good (members ((d*n+r)::times d s)) := by
  obtain ⟨L,law⟩ := exists_game
  have dist : (times d s).Nodup := nd.map (fun _ _ e => Nat.mul_left_cancel hd e)
  have fresh (m : ℕ) (big : B<m) : d*m+r ∉ times d s := by
    intro hit
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hit
    have lt := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (hs a ha).2 big) hd
    omega
  rw [extension_tests law _ dist (fresh _ (by omega)),extension_tests law _ dist (fresh _ large)]
  refine and_congr_right' (forall_congr' fun c => forall_congr' fun hc => ?_)
  unfold times at hc
  rw [List.sublists_map] at hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have sub := List.mem_sublists.mp hq
  have cap : (↑q : Pos).sum ≤ h := le_trans (sub.sum_le_sum (fun _ _ => Nat.zero_le _)) height
  exact row law hd r (s:=q) (fun a ha => hs a (sub.subset ha)) cap hn

def start (B h : ℕ) := max (B+1) (onset B h)

/-- A linear bound at every scale, for the full hereditary test. No
    divisibility of x by d and no hypothesis of initial goodness are needed. -/
theorem uniform_dilation (hs : Narrow B s) (height : (↑s : Pos).sum ≤ h)
    (nd : s.Nodup) (hd : 0<d) (hx : d*start B h ≤ x) :
    Good (members ((x+d*cycle B h)::times d s)) ↔
    Good (members (x::times d s)) := by
  have big : start B h ≤ x/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  obtain ⟨a,b⟩ := max_le_iff.mp big
  have shift := translated (r:=x%d) hd hs height nd a b
  rw [Nat.mul_add,add_right_comm (d*(x/d)),Nat.div_add_mod] at shift
  exact shift

/-- Every sufficiently large candidate reduces to one fixed finite
    window, including candidates outside the original lattice. -/
theorem window (hs : Narrow B s) (height : (↑s : Pos).sum ≤ h)
    (nd : s.Nodup) (hd : 0<d) (hx : d*start B h ≤ x) :
    ∃ y, d*start B h ≤ y ∧ y<d*(start B h+cycle B h) ∧
    (Good (members (x::times d s)) ↔ Good (members (y::times d s))) := by
  rw [Nat.mul_add]
  let u := d*start B h
  let v := d*cycle B h
  have pv : 0<v := Nat.mul_pos hd (pos_cycle _ _)
  let y := u+(x-u)%v
  have hy : u≤y := Nat.le_add_right _ _
  have by' : y<u+v := Nat.add_lt_add_left (Nat.mod_lt _ pv) _
  have e : y+v*((x-u)/v)=x := by
    have h₀ : u≤x := hx
    unfold y
    rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le h₀]
  refine ⟨y,hy,by',?_⟩
  have H := repeatPeriod (P:=fun z => Good (members (z::times d s)))
    (fun z hz => uniform_dilation hs height nd hd hz) y hy ((x-u)/v)
  change Good (members ((y+v*((x-u)/v))::times d s)) ↔ _ at H
  rw [e] at H
  exact H

#print axioms row
#print axioms uniform_dilation
#print axioms window
end BCert.Uniform
