import UniqueExtension

/- A local certificate in Bacher's game. Each proof gives one response
   to each legal move into a previously proved position. -/
namespace BCert.Strategy
open Multiset

def Loses (s : List ℕ) : Prop := ∀ L : Set Pos, IsPSet L → (↑s : Pos) ∈ L

def put (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y≤x then x :: y :: ys else y :: put x ys

def canonical : List ℕ → List ℕ
  | [] => []
  | x :: xs => put x (canonical xs)

theorem put_ok (x : ℕ) (xs : List ℕ) : (↑(put x xs) : Pos) = x ::ₘ (↑xs : Pos) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold put
    split
    · rfl
    · change y ::ₘ (↑(put x ys) : Pos) = x ::ₘ y ::ₘ (↑ys : Pos)
      rw [ih,cons_swap]

theorem canonical_ok (s : List ℕ) : (↑(canonical s) : Pos) = ↑s := by
  induction s with
  | nil => rfl
  | cons x xs ih => rw [canonical,put_ok,ih];rfl

def answer (q : List ℕ) (i : ℕ) : Option (List ℕ) :=
  ((children q)[i]?).map canonical

def check : List (List ℕ) → List (List ℕ) → ℕ → Bool
  | [], [], _ => true
  | q :: qs, t :: ts, z => answer q (z%6) == some t && check qs ts (z/6)
  | _, _, _ => false

def verify (s : List ℕ) (ts : List (List ℕ)) (z : ℕ) : Bool :=
  (s.all fun x => decide (0<x)) && check (children s) ts z

theorem response {qs ts : List (List ℕ)} {z : ℕ}
    (h : check qs ts z = true) {q : List ℕ} (hq : q ∈ qs) :
    ∃ w ∈ children q, canonical w ∈ ts := by
  induction qs generalizing ts z with
  | nil => simp at hq
  | cons a as ih =>
    cases ts with
    | nil => simp [check] at h
    | cons t ts =>
      simp only [check,Bool.and_eq_true,beq_iff_eq] at h
      rcases List.mem_cons.mp hq with rfl | k
      · have e := h.1
        unfold answer at e
        cases E : (children q)[z%6]? with
        | none => simp [E] at e
        | some w =>
          simp [E] at e
          exact ⟨w,List.mem_of_getElem? E,by simp [e]⟩
      obtain ⟨w,hw,e⟩ := ih h.2 k
      exact ⟨w,hw,List.mem_cons_of_mem _ e⟩

theorem node (s : List ℕ) (z : ℕ) (ts : List (List ℕ)) (h : ∀ t ∈ ts, Loses t)
    (ok : verify s ts z = true) : Loses s := by
  intro L law
  simp only [verify,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  apply (law _).mpr
  intro p m bad
  obtain ⟨q,hq,rfl⟩ := (move_iff s ok.1 _).mp m
  obtain ⟨w,hw,hm⟩ := response ok.2 hq
  have safe := h _ hm L law
  rw [canonical_ok] at safe
  exact (law _).mp bad _ ((move_iff q (child_pos ok.1 hq) ↑w).mpr ⟨w,hw,rfl⟩) safe

theorem leaf (s : List ℕ) (h : verify s [] 0 = true) : Loses s :=
  node s 0 [] (by simp) h

theorem node1 (s : List ℕ) (z : ℕ) {s0 : List ℕ}
    (p0 : Loses s0)
    (h : verify s [s0] z = true) : Loses s := by
  refine node s z _ ?_ h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro t (rfl)
  assumption

theorem node3 (s : List ℕ) (z : ℕ) {s0 s1 s2 : List ℕ}
    (p0 : Loses s0) (p1 : Loses s1) (p2 : Loses s2)
    (h : verify s [s0,s1,s2] z = true) : Loses s := by
  refine node s z _ ?_ h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro t (rfl|rfl|rfl) <;> assumption

theorem node6 (s : List ℕ) (z : ℕ) {s0 s1 s2 s3 s4 s5 : List ℕ}
    (p0 : Loses s0) (p1 : Loses s1) (p2 : Loses s2) (p3 : Loses s3) (p4 : Loses s4) (p5 : Loses s5)
    (h : verify s [s0,s1,s2,s3,s4,s5] z = true) : Loses s := by
  refine node s z _ ?_ h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro t (rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption

theorem assemble {s : List ℕ} (nd : s.Nodup)
    (ok : ∀ t ∈ s.sublists, t ≠ [] → Loses (canonical t)) : Good (members s) := by
  intro L law U hn hU
  let t := s.filter fun x => decide (x ∈ U)
  have sub : t.Sublist s := List.filter_sublist
  have eq : (↑t : Pos) = U.val := by
    apply le_antisymm
    · rw [le_iff_subset (coe_nodup.mpr (nd.sublist sub))]
      intro x h
      exact of_decide_eq_true (List.mem_filter.mp (mem_coe.mp h)).2
    · rw [le_iff_subset U.nodup]
      intro x h
      exact mem_coe.mpr (List.mem_filter.mpr ⟨hU h,decide_eq_true h⟩)
  have ne : t ≠ [] := by
    intro he
    obtain ⟨x,hx⟩ := hn
    change x ∈ U.val at hx
    rw [←eq,he] at hx
    simp at hx
  have H := ok t (List.mem_sublists.mpr sub) ne L law
  rw [canonical_ok,eq] at H
  exact H

#print axioms node
#print axioms assemble
end BCert.Strategy
