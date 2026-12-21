import PeakData
namespace BCert.SixPeak
open Six (sort sort_ok state)
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def ok (z y x : ℕ) : Bool := decide (0 < z ∧ z ≤ 36 ∧ y ≤ z ∧ x ≤ y ∧ x ≤ 6) &&
  used.testBit ((z*37+y)*7+x)
def small (z y x : ℕ) := wins.testBit ((z*37+y)*7+x)
def decode (s : List ℕ) : Option Bool :=
  match s with
  | [z] => if ok z 0 0 then some (small z 0 0) else none
  | [z,y] => if 0<y ∧ ok z y 0 then some (small z y 0) else none
  | [z,y,x] => if 0<x ∧ ok z y x then some (small z y x) else none
  | _ => none

def smallPeek (s : List ℕ) := decode (sort s)
def localRow (z y x : ℕ) : Bool :=
  !ok z y x || verifies (small z y x) (children (state z y x)) smallPeek
def localCheck : Bool :=
  (List.range 37).all fun z => (List.range 37).all fun y => (List.range 7).all (localRow z y)

theorem verify : localCheck = true := by decide +kernel
#print axioms verify
open Multiset

theorem extract {s : List ℕ} {v : Bool} (h : decode s = some v) :
    ∃ z y x, ok z y x = true ∧ s=state z y x ∧ v=small z y x := by
  unfold decode at h
  split at h
  · rename_i z
    split at h
    · exact ⟨z,0,0,by assumption,rfl,(Option.some.inj h).symm⟩
    · contradiction
  · rename_i z y
    split at h
    · rename_i b
      exact ⟨z,y,0,b.2,by simp [state,b.1.ne'],(Option.some.inj h).symm⟩
    · contradiction
  · rename_i z y x
    split at h
    · rename_i b
      exact ⟨z,y,x,b.2,by simp [state,b.1.ne'],(Option.some.inj h).symm⟩
    · contradiction
  · contradiction

theorem small_sound {L : Set Pos} (law : IsPSet L) (s : Pos) :
    ∀ q : List ℕ, ∀ v : Bool, (↑q : Pos)=s → smallPeek q=some v → (s ∈ L ↔ v=true) := by
  induction s using WellFounded.induction (measure (fun p : Pos => p.sum)).wf with
  | h s ih =>
    intro q v he hv
    obtain ⟨z,y,x,hb,hs,rfl⟩ := extract hv
    have eq : (↑(state z y x) : Pos) = s := by rw [←hs,sort_ok,he]
    clear he
    subst s
    have ok' := hb
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ok'
    have chk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp verify
      z (List.mem_range.mpr (by omega))) y (List.mem_range.mpr (by omega)))
      x (List.mem_range.mpr (by omega))
    simp only [localRow,hb,Bool.not_true,Bool.false_or] at chk
    have pos : ∀ a ∈ state z y x, 0<a := by
      unfold state
      split_ifs <;> simp <;> omega
    apply step law (children (state z y x)) (fun t => (↑t : Pos)) smallPeek
      (move_iff _ pos) chk
    intro t tm b tb
    have mov := (move_iff _ pos (↑t)).mpr ⟨t,tm,rfl⟩
    exact ih _ (decreases mov) _ _ rfl tb

#print axioms small_sound
end BCert.SixPeak
