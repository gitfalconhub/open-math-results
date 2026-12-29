import WordMoves

namespace BCert.GridProof
open Multiset

/-! A zero coordinate omits that heap. The case of equal heaps removes
exactly one occurrence. All positions use the original multiset rules. -/
def put (x : Nat) (s : Pos) := if x=0 then s else x ::ₘ s

def touch (x y : Nat) (s t : Pos) :=
  (0<y ∧ y≤x ∧ t=put (x-y) (y ::ₘ s)) ∨
  (0<x ∧ x≤y ∧ t=put (y-x) (x ::ₘ s))

def uses (x : Nat) (s t : Pos) :=
  ∃ a q, s = a ::ₘ q ∧ touch x a q t

variable {s t : Pos} {x y : Nat}

theorem swap (x y : Nat) (s : Pos) :
    put x (put y s) = put y (put x s) := by
  by_cases a : x=0
  · simp [a,put]
  by_cases b : y=0
  · simp [b,put]
  simp only [put,if_neg a,if_neg b]
  exact cons_swap _ _ _

theorem put_cons (x y : Nat) (s : Pos) :
    put x (y ::ₘ s) = y ::ₘ put x s := by
  unfold put
  split
  · rfl
  exact cons_swap _ _ _

theorem move_pair : Move s t ↔
    ∃ a b q, s = a ::ₘ b ::ₘ q ∧ 0 < b ∧ b ≤ a ∧ t = put (a-b) (b ::ₘ q) := by
  constructor
  · rintro ⟨a,b,m,v,w,z⟩
    obtain ⟨q,e⟩ := le_iff_exists_add.mp m
    rw [cons_add,cons_add,zero_add] at e
    refine ⟨a,b,q,e,v,w,?_⟩
    rw [z,e,erase_cons_head,put]
    split <;> split <;> first | rfl | omega
  rintro ⟨a,b,q,rfl,v,w,rfl⟩
  refine ⟨a,b,cons_le_cons _ (cons_le_cons _ (zero_le _)),v,w,?_⟩
  rw [erase_cons_head,put]
  split <;> split <;> first | rfl | omega

theorem touch_put (x y z : Nat) (s t : Pos) :
    touch x y (put z s) t ↔ ∃ v, touch x y s v ∧ t=put z v := by
  constructor
  · rintro (⟨a,b,rfl⟩ | ⟨a,b,rfl⟩)
    · exact ⟨_,.inl ⟨a,b,rfl⟩,by rw [swap z,put_cons z]⟩
    exact ⟨_,.inr ⟨a,b,rfl⟩,by rw [swap z,put_cons z]⟩
  rintro ⟨_,(⟨a,b,rfl⟩|⟨a,b,rfl⟩),rfl⟩
  · exact .inl ⟨a,b,by rw [swap z,put_cons z]⟩
  exact .inr ⟨a,b,by rw [swap z,put_cons z]⟩

theorem uses_put (x y : Nat) (s t : Pos) :
    uses x (put y s) t ↔ touch x y s t ∨ ∃ v, uses x s v ∧ t=put y v := by
  by_cases yz : y=0
  · subst y
    have no : ¬touch x 0 s t := by unfold touch; omega
    simp [no,show ∀ u, put 0 u=u by simp [put]]
  constructor
  · rintro ⟨a,q,e,h⟩
    rw [put,if_neg yz] at e
    rcases cons_eq_cons.mp e with ⟨rfl,rfl⟩|⟨_,u,rfl,rfl⟩
    · exact .inl h
    rw [←show put y u = y ::ₘ u by simp [put,yz]] at h
    obtain ⟨v,m,k⟩ := (touch_put _ _ _ _ _).mp h
    exact .inr ⟨v,⟨a,u,rfl,m⟩,k⟩
  rintro (a|⟨v,⟨b,q,rfl,m⟩,e⟩)
  · exact ⟨y,s,by simp [put,yz],a⟩
  exact ⟨b,put y q,put_cons _ _ _,(touch_put _ _ _ _ _).mpr ⟨v,m,e⟩⟩

theorem move_put (x : Nat) (s t : Pos) :
    Move (put x s) t ↔ uses x s t ∨ ∃ v, Move s v ∧ t=put x v := by
  by_cases zx : x=0
  · subst x
    have no : ¬uses 0 s t := by
      rintro ⟨a,q,_,h⟩
      unfold touch at h
      omega
    simp [no,show ∀ u, put 0 u=u by simp [put]]
  constructor
  · intro m
    obtain ⟨a,b,q,e,pos,le,rfl⟩ := move_pair.mp m
    rw [put,if_neg zx] at e
    rcases cons_eq_cons.mp e with ⟨rfl,rfl⟩ | ⟨_,v,rfl,ev⟩
    · exact .inl ⟨b,q,rfl,.inl ⟨pos,le,rfl⟩⟩
    rcases cons_eq_cons.mp ev with ⟨rfl,rfl⟩ | ⟨_,w,rfl,rfl⟩
    · exact .inl ⟨a,q,rfl,.inr ⟨pos,le,rfl⟩⟩
    refine .inr ⟨_,move_pair.mpr ⟨a,b,w,rfl,pos,le,rfl⟩,?_⟩
    rw [swap x,put_cons x,show put x w = x ::ₘ w by simp [put,zx]]
  rintro (⟨a,q,rfl,h⟩|⟨v,m,rfl⟩)
  · rw [put,if_neg zx]
    rcases h with h|h
    · exact move_pair.mpr ⟨x,a,q,rfl,h⟩
    exact move_pair.mpr ⟨a,x,q,cons_swap _ _ _,h⟩
  obtain ⟨a,b,q,rfl,pos,le,rfl⟩ := move_pair.mp m
  refine move_pair.mpr ⟨a,b,put x q,?_,pos,le,?_⟩
  · rw [put_cons,put_cons]
  rw [swap x,put_cons x]

#print axioms move_pair
#print axioms uses_put
#print axioms move_put
end BCert.GridProof
