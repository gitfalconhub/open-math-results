import SingleBook

/- A proposed exact rule for all fresh positive additions to a seed.
   The period and first column must both be least possible. -/
namespace BCert.Single

structure Pattern where
  seed : List ℕ
  start : ℕ
  period : ℕ
  early : ℕ
  later : ℕ
  first : ℕ
  width : ℕ

namespace Pattern

def predicts (e : Pattern) (n : ℕ) : Bool :=
  if n < e.start then e.early.testBit n else e.later.testBit (n%e.period)

def Exact (e : Pattern) : Prop :=
  ∀ n : ℕ, 0 < n → (Extends e.seed n ↔ e.predicts n = true)

def Repeats (s : List ℕ) (a p : ℕ) : Prop :=
  ∀ n ≥ a, Extends s n ↔ Extends s (n+p)

def Optimal (e : Pattern) : Prop :=
  0 < e.start ∧ 0 < e.period ∧ Repeats e.seed e.start e.period ∧
  ∀ a p : ℕ, 0 < a → 0 < p → Repeats e.seed a p → e.start ≤ a ∧ e.period ∣ p

def sharp (e : Pattern) : Bool :=
  decide (0 < e.start ∧ 0 < e.period) &&
  (decide (e.start=1) ||
   (e.predicts (e.start-1) != e.predicts (e.start-1+e.period))) &&
  ((List.range' 1 (e.period-1)).all fun r =>
    (List.range e.period).any fun k =>
      e.later.testBit k != e.later.testBit ((k+r)%e.period))

variable {e : Pattern}

theorem minimal (ans : e.Exact) (check : e.sharp = true) : e.Optimal := by
  simp only [sharp,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.any_eq_true,bne_iff_ne] at check
  obtain ⟨⟨⟨pt,pp⟩,edge⟩,rot⟩ := check
  have rep : Repeats e.seed e.start e.period := by
    intro n hn
    rw [ans _ (by omega),ans _ (by omega)]
    simp only [predicts,if_neg (show ¬ n < e.start by omega),
      if_neg (show ¬ n+e.period < e.start by omega),Nat.add_mod_right]
  refine ⟨pt,pp,rep,?_⟩
  intro a p pa hp same
  constructor
  · by_contra! h
    let x := e.start-1
    have pos : a ≤ x := by unfold x;omega
    have above : e.start ≤ x+p := by unfold x;omega
    have eq : Extends e.seed x ↔ Extends e.seed (x+e.period) := by
      rw [same x pos, same (x+e.period) (by omega),
        Nat.add_right_comm x e.period p]
      exact rep (x+p) above
    rw [ans _ (by omega),ans _ (by omega)] at eq
    exact (edge.resolve_left (by omega)) (Bool.eq_iff_iff.mpr eq)
  by_contra h
  have bound := Nat.mod_lt p pp
  have lo : 0 < p%e.period := Nat.pos_of_ne_zero (fun z => h (Nat.dvd_of_mod_eq_zero z))
  obtain ⟨k,m,ne⟩ := rot (p%e.period) (memRange lo (by omega))
  let n := k + e.period*(e.start+a)
  have low : e.start+a ≤ e.period*(e.start+a) :=
    by simpa using Nat.mul_le_mul_right (e.start+a) pp
  have ha : e.start+a ≤ n := by unfold n;omega
  have r : n%e.period=k := by
    unfold n
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (List.mem_range.mp m)]
  have eq := same n (by omega)
  rw [ans _ (by omega),ans _ (by omega)] at eq
  unfold predicts at eq
  rw [if_neg (by omega),if_neg (by omega),Nat.add_mod n p,r] at eq
  exact ne (Bool.eq_iff_iff.mpr eq)

#print axioms minimal
end Pattern
end BCert.Single
