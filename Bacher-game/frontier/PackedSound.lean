import PackedCheck

/- Soundness of a bounded table. Dynamic construction may choose the
   values in any way. Only acceptance of the completed table is used. -/
namespace BCert.Packed
open Multiset
variable {L : Set Pos} {n : ℕ} {g : Grid}

def Right (L : Set Pos) (g : Grid) (n : ℕ) (s : Pos) : Prop :=
  ∀ (y : ℕ) (c : List ℕ) (z : ℕ), (↑(y::c) : Pos) = s →
    0 < y → y ≤ n → reader g n c = some z → (s ∈ L ↔ z.testBit y = true)

private theorem diagonal (law : IsPSet L) {s : Pos}
    (ih : ∀ t, Move s t → Right L g n t) {a : List ℕ} {x z : ℕ}
    (pos : ∀ i ∈ x::x::a, 0 < i) (eq : (↑(x::x::a) : Pos) = s)
    (v : verifies (z.testBit x) (children (x::x::a)) (point (reader g n) n) = true) :
    s ∈ L ↔ z.testBit x = true := by
  subst s
  apply step law (children (x::x::a)) (fun t => (↑t : Pos)) (point (reader g n) n)
    (move_iff _ pos) v
  intro t ht u hu
  have k := ih _ ((move_iff _ pos (↑t : Pos)).mpr ⟨t,ht,rfl⟩)
  unfold point at hu
  cases e : norm t with
  | nil => simp [e] at hu
  | cons y c =>
    rw [e] at hu
    simp only at hu
    split at hu
    · rename_i h
      cases f : reader g n c with
      | none => simp [f] at hu
      | some r =>
        simp only [f,Option.map_some,Option.some.injEq] at hu
        rw [←hu]
        exact k y c r (by rw [←e,norm_ok]) h.1 h.2 f
    contradiction

private theorem major (law : IsPSet L) (ok : validGrid g n = true) {s : Pos}
    (ih : ∀ t, Move s t → Right L g n t)
    (y : ℕ) (c : List ℕ) (z : ℕ) (eq : (↑(y::c) : Pos) = s)
    (py : 0 < y) (hy : y ≤ n) (r : reader g n c = some z) (major : ∀ i ∈ c, i ≤ y) :
    s ∈ L ↔ z.testBit y = true := by
  cases c with
  | nil =>
    simp only [reader,Option.some.injEq] at r
    rw [←r,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : y < n+1)]
    apply iff_of_true _ rfl
    rw [←eq,law]
    intro t m
    obtain ⟨_,im,_⟩ := (move_iff [y] (by simpa) t).mp m
    simp [children,picks] at im
  | cons x a =>
    obtain ⟨w,_,h⟩ := extract ok r
    simp only [rowOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    have bound : ∀ i ∈ x::a, i ≤ x := by
      intro i m
      rcases List.mem_cons.mp m with rfl|m
      · exact le_rfl
      exact (h.1.1.1.2 i m).2
    have pos : ∀ i ∈ x::a, 0 < i := by
      intro i m
      rcases List.mem_cons.mp m with rfl|m
      · exact h.1.1.1.1.1
      exact (h.1.1.1.2 i m).1
    have xy := major x (by simp)
    rcases xy.eq_or_lt with hxy|lt
    · subst y
      have pp : ∀ i ∈ x::x::a, 0 < i := by
        intro i m
        rcases List.mem_cons.mp m with rfl|m
        · exact h.1.1.1.1.1
        exact pos _ m
      exact diagonal law ih pp eq h.1.2
    subst s
    have moves := edge_iff y (x::a) pos (fun i m => lt_of_le_of_lt (bound i m) lt) py
    apply step law (edges (x::a)) (target y) (sample (reader g n) y) moves
      (high_ok h.2 bound lt hy)
    intro e he u hval
    have k := ih _ ((moves _).mpr ⟨e,he,rfl⟩)
    have le : e.2 ≤ x := by
      simp only [edges,List.mem_append,List.mem_map] at he
      rcases he with ⟨_,_,rfl⟩|⟨i,m,rfl⟩
      · exact Nat.zero_le _
      exact bound i m
    unfold sample at hval
    cases f : reader g n e.1 with
    | none => simp [f] at hval
    | some r' =>
      simp only [f,Option.map_some,Option.some.injEq] at hval
      rw [←hval]
      exact k _ _ r' rfl (by omega) (by omega) f

theorem sound (law : IsPSet L) (ok : validGrid g n = true) (s : Pos) : Right L g n s := by
  induction s using WellFounded.induction (measure (fun t : Pos => t.sum)).wf with
  | h s ih =>
    have top := major law ok (s:=s) (fun t m => ih t (decreases m))
    intro y c z eq py hy r
    cases c with
    | nil => exact top _ _ _ eq py hy r (by simp)
    | cons x a =>
      obtain ⟨w,h,hr⟩ := extract ok r
      have info := hr
      simp only [rowOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at info
      rcases le_or_gt x y with le|lt
      · apply top y _ z eq py hy r
        intro i m
        rcases List.mem_cons.mp m with rfl|m
        · exact le
        exact (info.1.1.1.2 i m).2.trans le
      obtain ⟨b,e,big,t,f,v⟩ := transpose hr h py lt
      rw [v]
      exact top x _ _ (e.symm.trans eq) info.1.1.1.1.1 info.1.1.1.1.2 f big

#print axioms sound
end BCert.Packed
