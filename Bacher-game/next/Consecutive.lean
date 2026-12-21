import BacherTriple

/-!
A restriction on every candidate set for Roland Bacher's MO 401753.
The imported game definitions follow Sudharsan Rajendiran's formal statement.
-/
open Multiset OMA.S_mo_401753 BacherTriple
namespace BacherConsecutive

/-- Every nonempty finite subset passes Bacher's test. -/
def Good (S : Set ℕ) : Prop :=
  ∀ L : Set M, IsPSet L → ∀ T : Finset ℕ, T.Nonempty → (T : Set ℕ) ⊆ S → T.val ∈ L

private theorem decreases {p q : M} (h : Move p q) : q.sum < p.sum := by
  obtain ⟨x,y,hxy,hy,hle,rfl⟩ := h
  have hx : x ∈ p := mem_of_le hxy (by simp)
  have e := congrArg Multiset.sum (cons_erase hx)
  rw [sum_cons] at e
  split
  · omega
  · rw [sum_cons]; omega

private def loses (p : M) : Prop :=
  ∀ q : M, (h : Move p q) → ¬loses q
termination_by p.sum
decreasing_by exact decreases h

theorem exists_game : ∃ L : Set M, IsPSet L := by
  refine ⟨{p | loses p}, ?_⟩
  intro p
  change loses p ↔ ∀ q, Move p q → ¬loses q
  exact iff_of_eq (loses.eq_1 p)

variable {d a b z : ℕ} {S : Set ℕ}

private theorem subtract (hd : 0 < d) (ha : 0 < a) (tail : M) :
    Move ((d*(a+1)) ::ₘ (d*a) ::ₘ tail) (d ::ₘ (d*a) ::ₘ tail) := by
  have e : d*a < d*(a+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hd
  refine ⟨d*(a+1),d*a,cons_le_cons _ (cons_le_cons _ (zero_le _)),
    Nat.mul_pos hd ha,e.le,?_⟩
  rw [if_neg e.ne',erase_cons_head,mul_add,mul_one,Nat.add_sub_cancel_left]

private theorem pair {x y : ℕ} {L : Set M} (law : IsPSet L)
    (good : Good S) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    du x y ∈ L := by
  have hp := good L law {x,y} (by simp) (by
    intro w hw
    change w ∈ ({x,y} : Finset ℕ) at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl <;> assumption)
  rw [Finset.insert_val_of_notMem (by simpa using ne),Finset.singleton_val] at hp
  exact hp

theorem lower_odd (good : Good S) (hd : 0 < d) (ha : 0 < a)
    (lo : d*a ∈ S) (hi : d*(a+1) ∈ S) : a % 2 = 1 := by
  obtain ⟨L,law⟩ := exists_game
  have lt : d*a < d*(a+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hd
  have bad := (law _).mp (pair law good hi lo lt.ne') _ (subtract hd ha 0)
  by_contra h
  exact bad (even_ratio_pair law hd ha (by omega))

/-- If S contains two consecutive positive multiples of d, the lower is
the only odd multiple of d that can occur anywhere in S. -/
theorem only_odd (good : Good S) (hd : 0 < d) (ha : 0 < a)
    (lo : d*a ∈ S) (hi : d*(a+1) ∈ S) (hz : d*z ∈ S) (odd : z % 2 = 1) :
    z = a := by
  have oa := lower_odd good hd ha lo hi
  by_contra ne
  have hxy : d*(a+1) ≠ d*a := (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hd).ne'
  have hxz : d*(a+1) ≠ d*z := fun h => (show a+1 ≠ z by omega) (Nat.mul_left_cancel hd h)
  have hyz : d*a ≠ d*z := fun h => ne (Nat.mul_left_cancel hd h).symm
  obtain ⟨L,law⟩ := exists_game
  have ht := good L law {d*(a+1), d*a, d*z} (by simp) (by
    intro w hw
    change w ∈ ({d*(a+1),d*a,d*z} : Finset ℕ) at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> assumption)
  rw [Finset.insert_val_of_notMem (by simp [hxy,hxz]),
    Finset.insert_val_of_notMem (by simpa using hyz),Finset.singleton_val] at ht
  exact (law _).mp ht _ (subtract hd ha {d*z})
    ((scaled_triple_outcome law hd ha (show 0 < z by omega)).mpr (.inl ⟨oa,odd⟩))

/-- This applies even to pairs that are not consecutive within the sorted set. -/
theorem unique_pair (good : Good S) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (lo : d*a ∈ S) (hi : d*(a+1) ∈ S) (lo' : d*b ∈ S) (hi' : d*(b+1) ∈ S) :
    a = b :=
  (only_odd good hd ha lo hi lo' (lower_odd good hd hb lo' hi')).symm

#print axioms exists_game
#print axioms lower_odd
#print axioms only_odd
#print axioms unique_pair

end BacherConsecutive
