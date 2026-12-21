import SixSmall

namespace BCert.Six
open Multiset
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def keys : List (List ℕ) := [[],[3],[18],[3,3],[6,3],[9,3],[12,3],[15,3],[18,3]]
def mask (c : List ℕ) := (data c).getD 0
def bit (c : List ℕ) (z : ℕ) : Bool :=
  (mask c).testBit (if z<79 then z else 79+(z-79)%144)

def targets (c : List ℕ) : List Edge :=
  (children c).map (fun t => (sort t,0)) ++ c.map (fun a => (c,a))

def nextBit (z : ℕ) (e : Edge) : Option Bool := some (bit e.1 (z-e.2))

def legal (c : List ℕ) : Bool :=
  (c.all fun x => decide (0<x ∧ x≤18)) &&
  ((targets c).all fun e => decide (e.1∈keys ∧ e.2≤18))
def certify (c : List ℕ) (z : ℕ) : Bool :=
  if z≤18 then smallPeek (z::c) == some (bit c z)
  else verifies (bit c z) (targets c) (nextBit z)

theorem table_ok :
    (keys.all fun c => legal c && (List.range' 1 240).all (certify c)) = true := by
  decide +kernel

#print axioms table_ok

theorem bounded {c : List ℕ} (hc : c∈keys) :
    (∀ x ∈ c, 0<x ∧ x≤18) ∧ (∀ e ∈ targets c, e.1∈keys ∧ e.2≤18) := by
  have p := List.all_eq_true.mp table_ok c hc
  simp only [Bool.and_eq_true] at p
  have H := p.1
  simpa only [legal,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using H

theorem bit_shift (c : List ℕ) {z : ℕ} (h : 79≤z) : bit c (z+144) = bit c z := by
  unfold bit
  rw [if_neg (by omega),if_neg (by omega),show z+144-79=z-79+144 by omega,Nat.add_mod_right]

theorem certify_all {c : List ℕ} (hc : c∈keys) (z : ℕ) (hz : 0<z) :
    certify c z = true := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases lt : z≤240
    · have p := List.all_eq_true.mp table_ok c hc
      simp only [Bool.and_eq_true] at p
      have small := p.2
      exact List.all_eq_true.mp small z (memRange hz (by omega))
    let y := z-144
    have big : 97≤y := by dsimp [y];omega
    have eq : y+144=z := by dsimp [y];omega
    have old := ih y (by omega) (by omega)
    have shift (e : Edge) (m : e∈targets c) : nextBit (y+144) e = nextBit y e := by
      have b := (bounded hc).2 e m
      unfold nextBit
      rw [show y+144-e.2=y-e.2+144 by omega,bit_shift _ (by omega)]
    rw [←eq]
    simp only [certify,if_neg (show ¬y≤18 by omega),if_neg (show ¬y+144≤18 by omega),
      bit_shift _ (show 79≤y by omega),verifies] at old ⊢
    cases hb : bit c y <;> simp only [hb,Bool.false_eq_true,if_false,if_true] at old ⊢
    case true =>
      rw [List.all_eq_true] at old ⊢
      intro e m
      rw [shift e m]
      exact old e m
    case false =>
      rw [List.any_eq_true] at old ⊢
      obtain ⟨e,m,b⟩ := old
      exact ⟨e,m,by rw [shift e m];exact b⟩

private theorem target_iff {z : ℕ} {c : List ℕ} (hc : c ∈ keys) (hz : 18<z) (t : Pos) :
    Move (↑(z::c)) t ↔ ∃ e ∈ targets c, target z e = t := by
  have pos : ∀ a ∈ c, 0 < a := fun a m => ((bounded hc).1 a m).1
  have big : ∀ a ∈ c, a < z := fun a m => lt_of_le_of_lt ((bounded hc).1 a m).2 hz
  rw [large_moves z c pos big (by omega) t]
  simp only [targets,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨q,m,eq⟩|⟨a,m,eq⟩)
    · exact ⟨(sort q,0),Or.inl ⟨q,m,rfl⟩,by change (z ::ₘ (↑(sort q) : Pos)) = t; rw [sort_ok]; exact eq⟩
    · exact ⟨(c,a),Or.inr ⟨a,m,rfl⟩,eq⟩
  · rintro ⟨e,(⟨q,m,rfl⟩|⟨a,m,rfl⟩),eq⟩
    · exact Or.inl ⟨q,m,by change (z ::ₘ (↑(sort q) : Pos)) = t at eq; rw [sort_ok] at eq; exact eq⟩
    · exact Or.inr ⟨a,m,eq⟩

private theorem sound_aux {L : Set Pos} (law : IsPSet L) (s : Pos) :
    ∀ (z : ℕ) (c : List ℕ), (↑(z::c) : Pos) = s → c ∈ keys → 0<z → (s ∈ L ↔ bit c z=true) := by
  induction s using WellFounded.induction (measure (fun p : Pos => p.sum)).wf with
  | h s ih =>
    rintro z c rfl hc hz
    have h := certify_all hc z hz
    unfold certify at h
    split at h
    · exact small_sound law _ _ _ rfl (beq_iff_eq.mp h)
    · rename_i big
      have moves := target_iff hc (show 18<z by omega)
      apply step law (targets c) (target z) (nextBit z) moves h
      intro e m u b
      have mov := (moves _).mpr ⟨e,m,rfl⟩
      have v := (bounded hc).2 e m
      have eq : bit e.1 (z-e.2) = u := Option.some.inj b
      rw [←eq]
      exact ih _ (decreases mov) _ _ rfl v.1 (by omega)

theorem exact_row {L : Set Pos} (law : IsPSet L) {c : List ℕ} (hc : c∈keys)
    {z : ℕ} (hz : 0<z) : (↑(z::c) : Pos) ∈ L ↔ bit c z=true :=
  sound_aux law _ z c rfl hc hz

#print axioms exact_row
end BCert.Six
