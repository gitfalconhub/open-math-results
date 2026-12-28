import Row12F
import Row12Moves

/-!
Four-heap moves for the subtractive Euclidean game (MathOverflow 401753).
The parity classes in Anchor are due to Ho2ru, Left to Solve note 2625693.
-/
namespace BCert.Magnify
open Multiset

def Q (L : Set Pos) (a b c : ℕ) : Prop :=
  c ::ₘ b ::ₘ a ::ₘ 1 ::ₘ (0 : Pos) ∈ L

def R (L : Set Pos) (a b : ℕ) : Prop :=
  b ::ₘ a ::ₘ 1 ::ₘ (0 : Pos) ∈ L

variable {L : Set Pos} {a b c t : ℕ}

theorem swap₁₂ (L : Set Pos) (a b c : ℕ) : Q L a b c ↔ Q L b a c := by
  unfold Q
  rw [cons_swap b a]

theorem swap₂₃ (L : Set Pos) (a b c : ℕ) : Q L a b c ↔ Q L a c b := by
  unfold Q
  rw [cons_swap c b]

theorem swap₁₃ (L : Set Pos) (a b c : ℕ) : Q L a b c ↔ Q L c b a := by
  unfold Q
  rw [cons_swap c b,cons_swap c a,cons_swap b a]

theorem oddN (law : IsPSet L) (ha : a%2=1) (hb : b%2=1) (hc : c%2=1) :
    ¬ Q L a b c := by
  intro h
  have bad := (Anchor.odd_iff law (s:=c ::ₘ b ::ₘ a ::ₘ 1 ::ₘ 0)
    (by simp) (by simp [ha,hb,hc])).mp h
  simp at bad

theorem maxP (law : IsPSet L) (ha : a%2=1) (hb : b%2=1) (hc : c%2=0)
    (ac : a<c) (bc : b<c) : Q L a b c :=
  Anchor.even_four ⟨ha,hb,hc,ac,bc⟩ L law

theorem subtract₃ (law : IsPSet L) (ht : t ∈ [b,a,1]) (lt : t<c)
    (pt : 0<t) (p : Q L a b (c-t)) : ¬ Q L a b c := by
  intro h
  apply (law _).mp h _ _ p
  refine ⟨c,t,cons_le_cons _ (singleton_le.mpr ?_),pt,lt.le,?_⟩
  · simpa using ht
  rw [if_neg lt.ne',erase_cons_head]

theorem down₃ (law : IsPSet L) (hc : 1<c) (p : Q L a b (c-1)) :
    ¬ Q L a b c := subtract₃ law (by simp) hc (by omega) p

theorem down₂ (law : IsPSet L) (hb : 1<b) (p : Q L a (b-1) c) :
    ¬ Q L a b c := by
  rw [swap₂₃] at p ⊢
  exact down₃ law hb p

theorem down₁ (law : IsPSet L) (ha : 1<a) (p : Q L (a-1) b c) :
    ¬ Q L a b c := by
  rw [swap₁₃] at p ⊢
  exact down₃ law ha p

theorem erase (law : IsPSet L) (ha : 0<a) (p : R L a c) : ¬ Q L a a c := by
  rw [swap₂₃]
  intro h
  apply (law _).mp h _ _ p
  exact ⟨a,a,cons_le_cons _ (singleton_le.mpr (by simp)),ha,le_rfl,
    by rw [if_pos rfl,erase_cons_head]⟩

theorem ordered (law : IsPSet L) (ha : 1<a) (ab : a<b) (bc : b<c)
    (h₁ : ¬Q L (a-1) b c) (h₂ : ¬Q L a (b-1) c)
    (h₃ : ¬Q L a b (c-1)) (h₄ : ¬Q L a (b-a) c)
    (h₅ : ¬Q L a b (c-a)) (h₆ : ¬Q L a b (c-b)) : Q L a b c := by
  have hb : 1<b := by omega
  have M := large_moves c [b,a,1] (by simp; omega) (by simp; omega) (by omega)
  have Y : children [b,a,1] = [[b-a,a,1],[b-1,a,1],[a-1,b,1]] := by
    simp [children,picks,play,max_eq_left ab.le,min_eq_right ab.le,ab.ne',
      max_eq_left ha.le,min_eq_right ha.le,ha.ne',
      max_eq_left hb.le,min_eq_right hb.le,hb.ne']
  apply (law _).mpr
  intro t ht
  rcases (M t).mp ht with ⟨q,m,rfl⟩|⟨a',m,rfl⟩
  · rw [Y] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact h₄
    · exact h₂
    · exact fun j => h₁ ((swap₁₂ L _ _ _).mpr j)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact h₆
    · exact h₅
    · exact h₃

theorem duplicate (law : IsPSet L) (ha : 1<a) (ac : a<c)
    (h₁ : ¬Q L (a-1) a c) (h₂ : ¬R L a c)
    (h₃ : ¬Q L a a (c-1)) (h₄ : ¬Q L a a (c-a)) : Q L a a c := by
  have M := large_moves c [a,a,1] (by simp; omega) (by simp; omega) (by omega)
  have Y : children [a,a,1] = [[a,1],[a-1,a,1],[a-1,a,1]] := by
    simp [children,picks,play,max_eq_left ha.le,min_eq_right ha.le,ha.ne']
  apply (law _).mpr
  intro t ht
  rcases (M t).mp ht with ⟨q,m,rfl⟩|⟨a',m,rfl⟩
  · rw [Y] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at m
    rcases m with rfl|rfl
    · exact h₂
    · exact fun j => h₁ ((swap₁₂ L _ _ _).mpr j)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact h₄
    · exact h₄
    · exact h₃

end BCert.Magnify
